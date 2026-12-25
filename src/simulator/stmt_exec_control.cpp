#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "simulator/covergroup_instance.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/exec_task.h"
#include "simulator/foreach_dims.h"
#include "simulator/pattern_match.h"
#include "simulator/process.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/static_aggregate.h"
#include "simulator/stmt_exec.h"
#include "simulator/stmt_exec_internal.h"
#include "simulator/stmt_result.h"
#include "simulator/vcd_dump_state.h"
#include "simulator/vcd_writer.h"

namespace delta {

static std::string_view BlockFrameName(const Stmt* stmt, SimContext& ctx) {
  return BlockOpensScope(*stmt) ? ctx.StmtFrameName(stmt) : std::string_view{};
}

static std::string_view EnterBlockScope(const Stmt* stmt, SimContext& ctx,
                                        Arena& arena) {
  std::string_view frame = BlockFrameName(stmt, ctx);
  if (frame.empty()) return frame;
  ctx.PushStaticScope(frame);
  RestoreBlockAggregates(*stmt, frame, ctx);
  if (!stmt->label.empty()) {
    ctx.RegisterNamedScope(stmt->label, ctx.CurrentProcess());
    ctx.PushActiveNamedScope(stmt->label);
    SampleAtBlockEvent(stmt->label, true, ctx, arena);
  }
  return frame;
}

static void TeardownBlockScope(const Stmt* stmt, SimContext& ctx, Arena& arena,
                               std::string_view frame, bool ended) {
  if (frame.empty()) return;
  if (!stmt->label.empty()) {
    if (ended) SampleAtBlockEvent(stmt->label, false, ctx, arena);
    ctx.PopActiveNamedScope();
    ctx.UnregisterNamedScope(stmt->label, ctx.CurrentProcess());
  }
  RetainBlockAggregates(*stmt, frame, ctx, arena);
  ctx.PopStaticScope(frame);
}

static void RecordVcdScopeKind(const std::string& path, std::string_view level,
                               SimContext& ctx) {
  if (const ModuleItem* sub = ctx.FindFunction(level)) {
    ctx.Vcd().SetVcdScopeKind(path, sub->kind == ModuleItemKind::kTaskDecl
                                        ? VcdScopeKind::kTask
                                        : VcdScopeKind::kFunction);
  } else if (ctx.Vcd().GetVcdScopeKind(path) != VcdScopeKind::kFork) {
    ctx.Vcd().SetVcdScopeKind(path, VcdScopeKind::kBegin);
  }
}

std::string ActiveNamedScopePath(SimContext& ctx) {
  const std::vector<std::string_view>& scopes = ctx.ActiveNamedScopes();
  size_t first = 0;
  for (size_t i = scopes.size(); i-- > 0;) {
    if (ctx.FindFunction(scopes[i]) != nullptr) {
      first = i;
      break;
    }
  }
  std::string path = ctx.ActiveInstancePrefix();
  for (size_t i = first; i < scopes.size(); ++i) {
    if (i > first) path += '.';
    path += scopes[i];
    RecordVcdScopeKind(path, scopes[i], ctx);
  }
  return path;
}

std::string_view BindNamedBlockVariable(std::string_view name,
                                        SimContext& ctx) {
  if (ctx.ActiveNamedScopes().empty()) return {};
  std::string path = ActiveNamedScopePath(ctx) + "." + std::string(name);
  path.insert(ctx.ActiveInstancePrefix().size(), ctx.ActiveGenBlockPrefix());
  const std::string& key = *ctx.GetArena().Create<std::string>(std::move(path));
  ctx.RegisterBlockVariable(key);
  ctx.AliasVariable(key, name);
  return key;
}

ExecTask ExecBlock(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  bool named = !stmt->label.empty();
  std::string_view frame = EnterBlockScope(stmt, ctx, arena);
  for (auto* s : stmt->stmts) {
    auto result = co_await ExecStmt(s, ctx, arena);
    if (result == StmtResult::kDisable) {
      if (named && ctx.GetDisableTarget() == stmt->label) {
        ctx.ClearDisableTarget();
        TeardownBlockScope(stmt, ctx, arena, frame, false);
        co_return StmtResult::kDone;
      }
      TeardownBlockScope(stmt, ctx, arena, frame, false);
      co_return StmtResult::kDisable;
    }
    if (result != StmtResult::kDone) {
      TeardownBlockScope(stmt, ctx, arena, frame, true);
      co_return result;
    }
    if (ctx.StopRequested()) {
      TeardownBlockScope(stmt, ctx, arena, frame, true);
      co_return StmtResult::kDone;
    }

    if (auto* cur = ctx.CurrentProcess(); cur && !cur->active) {
      TeardownBlockScope(stmt, ctx, arena, frame, false);
      co_return StmtResult::kDone;
    }
  }
  TeardownBlockScope(stmt, ctx, arena, frame, true);
  co_return StmtResult::kDone;
}

static const Stmt* FindFinalElse(const Stmt* stmt) {
  const Stmt* cur = stmt;
  while (cur->else_branch && cur->else_branch->kind == StmtKind::kIf) {
    cur = cur->else_branch;
  }
  return cur->else_branch;
}

static ExecTask ExecUniqueIf(const Stmt* stmt, CaseQualifier qual,
                             SimContext& ctx, Arena& arena) {
  auto info = EvalUniqueIfChain(stmt, ctx, arena);

  if (info.match_count > 1) {
    ctx.AddPendingViolation(stmt->range.start,
                            "unique if: multiple conditions matched",
                            Subclause("12.4.2.1"), qual);
  }
  if (info.first_match) {
    if (info.scoped) ctx.RestoreScope(std::move(info.bound));
    auto r = co_await ExecStmt(info.first_match->then_branch, ctx, arena);
    if (info.scoped) ctx.PopScope();
    co_return r;
  }
  if (const Stmt* final_else = FindFinalElse(stmt)) {
    co_return co_await ExecStmt(final_else, ctx, arena);
  }
  if (qual == CaseQualifier::kUnique) {
    ctx.AddPendingViolation(stmt->range.start,
                            "unique if: no condition matched",
                            Subclause("12.4.2.1"), qual);
  }
  co_return StmtResult::kDone;
}

static ExecTask ExecPriorityIf(const Stmt* stmt, SimContext& ctx,
                               Arena& arena) {
  for (const Stmt* cur = stmt; cur && cur->kind == StmtKind::kIf;
       cur = cur->else_branch) {
    bool scoped = false;
    if (EnterIfPredicate(cur->condition, ctx, arena, scoped)) {
      auto r = co_await ExecStmt(cur->then_branch, ctx, arena);
      if (scoped) ctx.PopScope();
      co_return r;
    }
    if (scoped) ctx.PopScope();
  }
  if (const Stmt* final_else = FindFinalElse(stmt)) {
    co_return co_await ExecStmt(final_else, ctx, arena);
  }
  ctx.AddPendingViolation(stmt->range.start,
                          "priority if: no condition matched",
                          Subclause("12.4.2.1"), CaseQualifier::kPriority);
  co_return StmtResult::kDone;
}

static ExecTask ExecIfBindingPredicate(const Stmt* stmt, SimContext& ctx,
                                       Arena& arena) {
  ctx.PushScope();
  if (EvalMatchesPredicate(stmt->condition, ctx, arena)) {
    auto r = co_await ExecStmt(stmt->then_branch, ctx, arena);
    ctx.PopScope();
    co_return r;
  }
  ctx.PopScope();
  if (stmt->else_branch == nullptr) co_return StmtResult::kDone;
  co_return co_await ExecStmt(stmt->else_branch, ctx, arena);
}

static ExecTask ExecPlainIf(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (PatternBindsIdentifiers(stmt->condition)) {
    co_return co_await ExecIfBindingPredicate(stmt, ctx, arena);
  }
  if (EvalExpr(stmt->condition, ctx, arena).IsTruthy()) {
    co_return co_await ExecStmt(stmt->then_branch, ctx, arena);
  }
  if (stmt->else_branch == nullptr) co_return StmtResult::kDone;
  co_return co_await ExecStmt(stmt->else_branch, ctx, arena);
}

ExecTask ExecIf(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  bool labeled = !stmt->label.empty();
  if (labeled) ctx.PushStaticScope(ctx.StmtFrameName(stmt));
  auto qual = stmt->qualifier;
  StmtResult r = StmtResult::kDone;
  if (qual == CaseQualifier::kUnique || qual == CaseQualifier::kUnique0) {
    r = co_await ExecUniqueIf(stmt, qual, ctx, arena);
  } else if (qual == CaseQualifier::kPriority) {
    r = co_await ExecPriorityIf(stmt, ctx, arena);
  } else {
    r = co_await ExecPlainIf(stmt, ctx, arena);
  }
  if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
  co_return r;
}

static void CreateForInitVars(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  for (size_t i = 0; i < stmt->for_inits.size(); ++i) {
    if (stmt->for_init_types[i].kind == DataTypeKind::kImplicit) continue;
    CreateFuncLocalVar(stmt->for_inits[i]->lhs->text, stmt->for_init_types[i],
                       nullptr, ctx, arena);
  }
}

static bool HasTypedForInit(const Stmt* stmt) {
  for (const auto& t : stmt->for_init_types) {
    if (t.kind != DataTypeKind::kImplicit) return true;
  }
  return false;
}

static void EnterLoopLabelScope(const Stmt* stmt, SimContext& ctx,
                                bool labeled) {
  if (!labeled) return;
  ctx.PushStaticScope(ctx.StmtFrameName(stmt));
  ctx.RegisterNamedScope(stmt->label, ctx.CurrentProcess());
}

static void ExitLoopLabelScope(const Stmt* stmt, SimContext& ctx,
                               bool labeled) {
  if (!labeled) return;
  ctx.UnregisterNamedScope(stmt->label, ctx.CurrentProcess());
  ctx.PopStaticScope(ctx.StmtFrameName(stmt));
}

static void TeardownForScopes(const Stmt* stmt, SimContext& ctx, bool scoped,
                              bool labeled) {
  if (scoped) ctx.PopScope();
  ExitLoopLabelScope(stmt, ctx, labeled);
}

enum class LoopAction : std::uint8_t { kKeepLooping, kBreakLoop, kPropagate };

static LoopAction ClassifyLoopBodyResult(StmtResult result) {
  if (result == StmtResult::kBreak) return LoopAction::kBreakLoop;
  if (result != StmtResult::kDone && result != StmtResult::kContinue) {
    return LoopAction::kPropagate;
  }
  return LoopAction::kKeepLooping;
}

static bool LoopDisableTargetsOwnLabel(const Stmt* stmt, StmtResult result,
                                       bool labeled, SimContext& ctx) {
  if (result != StmtResult::kDisable || !labeled) return false;
  if (ctx.GetDisableTarget() != stmt->label) return false;
  ctx.ClearDisableTarget();
  return true;
}

static bool ForConditionHolds(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (!stmt->for_cond) return true;
  auto cond = EvalExpr(stmt->for_cond, ctx, arena);
  return cond.IsTruthy();
}

ExecTask ExecFor(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  bool labeled = !stmt->label.empty();
  EnterLoopLabelScope(stmt, ctx, labeled);
  bool scoped = HasTypedForInit(stmt);
  if (scoped) ctx.PushScope();
  CreateForInitVars(stmt, ctx, arena);
  for (auto* init : stmt->for_inits) co_await ExecStmt(init, ctx, arena);
  while (ProcessGoesOn(ctx)) {
    if (!ForConditionHolds(stmt, ctx, arena)) break;
    auto result = co_await ExecStmt(stmt->for_body, ctx, arena);
    auto action = ClassifyLoopBodyResult(result);
    if (action == LoopAction::kBreakLoop) break;
    if (action == LoopAction::kPropagate) {
      if (LoopDisableTargetsOwnLabel(stmt, result, labeled, ctx)) break;
      TeardownForScopes(stmt, ctx, scoped, labeled);
      co_return result;
    }
    for (auto* step : stmt->for_steps) co_await ExecStmt(step, ctx, arena);
  }
  TeardownForScopes(stmt, ctx, scoped, labeled);
  co_return StmtResult::kDone;
}

ExecTask ExecWhile(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  bool labeled = !stmt->label.empty();
  if (labeled) ctx.PushStaticScope(ctx.StmtFrameName(stmt));
  while (ProcessGoesOn(ctx)) {
    auto cond = EvalExpr(stmt->condition, ctx, arena);
    if (!cond.IsTruthy()) break;
    auto result = co_await ExecStmt(stmt->body, ctx, arena);
    if (result == StmtResult::kBreak) break;
    if (result != StmtResult::kDone && result != StmtResult::kContinue) {
      if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
      co_return result;
    }
  }
  if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
  co_return StmtResult::kDone;
}

ExecTask ExecForever(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  bool labeled = !stmt->label.empty();
  if (labeled) ctx.PushStaticScope(ctx.StmtFrameName(stmt));
  while (ProcessGoesOn(ctx)) {
    auto result = co_await ExecStmt(stmt->body, ctx, arena);
    if (result == StmtResult::kBreak) break;
    if (result != StmtResult::kDone && result != StmtResult::kContinue) {
      if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
      co_return result;
    }
  }
  if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
  co_return StmtResult::kDone;
}

uint64_t RepeatIterationCount(const Logic4Vec& count_val) {
  if (count_val.is_real) {
    double rounded = std::round(RealVecToDouble(count_val));
    return rounded <= 0 ? 0 : static_cast<uint64_t>(std::min(rounded, 1.8e19));
  }
  if (!count_val.IsKnown()) return 0;
  if (count_val.is_signed && count_val.width > 0) {
    uint32_t msb_word = (count_val.width - 1) / 64;
    uint64_t msb_mask = uint64_t{1} << ((count_val.width - 1) % 64);
    if (count_val.words[msb_word].aval & msb_mask) return 0;
  }
  for (uint32_t i = 1; i < count_val.nwords; ++i) {
    if (count_val.words[i].aval != 0) return UINT64_MAX;
  }
  return count_val.ToUint64();
}

std::optional<uint64_t> LoopIterationLimit(const Stmt* stmt, SimContext& ctx,
                                           Arena& arena) {
  if (stmt->kind != StmtKind::kRepeat) return std::nullopt;
  return RepeatIterationCount(EvalExpr(stmt->condition, ctx, arena));
}

ExecTask ExecRepeat(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  bool labeled = !stmt->label.empty();
  if (labeled) ctx.PushStaticScope(ctx.StmtFrameName(stmt));
  uint64_t count = RepeatIterationCount(EvalExpr(stmt->condition, ctx, arena));
  for (uint64_t i = 0; i < count && ProcessGoesOn(ctx); ++i) {
    auto result = co_await ExecStmt(stmt->body, ctx, arena);
    if (result == StmtResult::kBreak) break;
    if (result != StmtResult::kDone && result != StmtResult::kContinue) {
      if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
      co_return result;
    }
  }
  if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
  co_return StmtResult::kDone;
}

ExecTask ExecDoWhile(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  bool labeled = !stmt->label.empty();
  if (labeled) ctx.PushStaticScope(ctx.StmtFrameName(stmt));
  do {
    auto result = co_await ExecStmt(stmt->body, ctx, arena);
    if (result == StmtResult::kBreak) break;
    if (result != StmtResult::kDone && result != StmtResult::kContinue) {
      if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
      co_return result;
    }
    auto cond = EvalExpr(stmt->condition, ctx, arena);
    if (!cond.IsTruthy()) break;
  } while (ProcessGoesOn(ctx));
  if (labeled) ctx.PopStaticScope(ctx.StmtFrameName(stmt));
  co_return StmtResult::kDone;
}

static uint32_t GetArraySize(const Stmt* stmt, SimContext& ctx) {
  std::string name = GetForeachArrayName(stmt->expr);
  return name.empty() ? 0 : ForeachArraySize(name, ctx);
}

static bool ForeachOnWildcardAssoc(const AssocArrayObject* aa,
                                   const std::string& arr_name, SimContext& ctx,
                                   SourceLoc loc) {
  if (aa == nullptr || !aa->is_wildcard) return false;
  ctx.GetDiag().Error(
      loc,
      "foreach not allowed on wildcard associative array '" + arr_name + "'",
      Subclause("7.8.1"));
  return true;
}

struct ForeachSetup {
  std::string arr_name;
  uint32_t size = 0;
  int64_t lo = 0;
  bool bail = false;
  std::vector<Logic4Vec> keys;
  bool string_keys = false;
  AssocArrayObject* aa = nullptr;
  std::vector<ForeachDim> dims;
  ForeachElementLevels levels;
};

static ForeachSetup ComputeForeachSetup(const Stmt* stmt, SimContext& ctx,
                                        Arena& arena) {
  ForeachSetup setup;
  setup.arr_name = GetForeachArrayName(stmt->expr);
  AssocArrayObject* aa = FindAssocArrayOfBase(stmt->expr, ctx, arena);
  if (ForeachOnWildcardAssoc(aa, setup.arr_name, ctx, stmt->range.start)) {
    setup.bail = true;
    return setup;
  }
  if (aa != nullptr) {
    setup.keys = AssocIndexValues(aa, arena);
    setup.string_keys = aa->is_string_key;
    setup.aa = aa;
    setup.size = static_cast<uint32_t>(setup.keys.size());
  } else if (const QueueObject* q = FindQueueOfBase(stmt->expr, ctx, arena)) {
    setup.size = static_cast<uint32_t>(q->elements.size());
  } else if (const StructFieldInfo* member =
                 ResolveStructMember(stmt->expr, ctx)) {
    setup.dims = StructMemberForeachDims(stmt, *member);
    setup.size =
        member->elem_dims.empty() && member->packed_dims.empty()
            ? StringMemberLength(stmt->expr, ctx)
            : static_cast<uint32_t>(ForeachCombinationCount(setup.dims));
  } else if (ClassArrayRef ref;
             ResolveClassArray(stmt->expr, ctx, arena, ref)) {
    setup.size = ref.size;
    setup.lo = ref.lo;
    setup.dims = ClassArrayForeachDims(stmt, ref, ctx);
    setup.levels = ForeachElementLevelsOf(stmt, ctx);
  } else if (std::vector<ForeachDim> property = PropertyForeachDims(stmt, ctx);
             !property.empty()) {
    setup.size = static_cast<uint32_t>(ForeachCombinationCount(property));
    setup.dims = std::move(property);
  } else {
    setup.size = GetArraySize(stmt, ctx);
    setup.dims = DeclaredForeachDims(stmt, ctx);
    setup.levels = ForeachElementLevelsOf(stmt, ctx);
  }
  if (setup.size == 0) setup.bail = true;
  return setup;
}

static std::string_view ForeachIterName(const Stmt* stmt) {
  if (!stmt->foreach_vars.empty() && !stmt->foreach_vars[0].empty()) {
    return stmt->foreach_vars[0];
  }
  return {};
}

static void SetForeachIterVar(Variable* iter_var, const ForeachSetup& setup,
                              uint32_t i, Arena& arena) {
  if (!iter_var) return;
  if (!setup.keys.empty()) {
    iter_var->value = setup.keys[i];
    iter_var->is_string = setup.string_keys;
    return;
  }
  iter_var->value =
      MakeLogic4VecVal(arena, 32, static_cast<uint64_t>(setup.lo + i));
  iter_var->value.is_signed = iter_var->is_signed;
}

static Variable* CreateForeachIterVar(std::string_view iter_name,
                                      const ForeachSetup& setup,
                                      SimContext& ctx) {
  if (iter_name.empty()) return nullptr;
  Variable* iter_var = ctx.CreateLocalVariable(iter_name, 32);
  TypeForeachIterVar(iter_name, iter_var, setup.aa, ctx);
  iter_var->is_signed = setup.aa == nullptr ||
                        (!setup.aa->is_string_key && setup.aa->is_index_signed);
  return iter_var;
}

static void TeardownForeachScopes(const Stmt* stmt, SimContext& ctx,
                                  bool labeled) {
  ctx.PopScope();
  ExitLoopLabelScope(stmt, ctx, labeled);
}

static ExecTask ExecForeachPackedTail(const Stmt* stmt, SimContext& ctx,
                                      Arena& arena,
                                      const ForeachLevelVars& levels) {
  ForeachPackedTail tail = ForeachPackedTailOf(levels);
  const uint64_t kTotal = ForeachCombinationCount(tail.dims);
  for (uint64_t n = 0; n < kTotal && !ctx.StopRequested(); ++n) {
    SetForeachDimVars(tail.dims, tail.vars, n, arena);
    auto result = co_await ExecStmt(stmt->body, ctx, arena);
    if (ClassifyLoopBodyResult(result) != LoopAction::kKeepLooping)
      co_return result;
  }
  co_return StmtResult::kDone;
}

static ExecTask ExecForeachQueueLevels(const Stmt* stmt, SimContext& ctx,
                                       Arena& arena,
                                       const ForeachLevelVars& levels,
                                       const QueueObject* q) {
  const ForeachLevelVars kRest{.vars = levels.vars.subspan(1),
                               .shape = levels.shape};
  if (levels.vars.front() == nullptr)
    co_return co_await ExecForeachPackedTail(stmt, ctx, arena, kRest);
  for (uint32_t p = 0; p < q->elements.size() && !ctx.StopRequested(); ++p) {
    levels.vars.front()->value = ForeachElementIndex(*q, p, arena);
    auto result =
        kRest.vars.empty() || !q->elements_are_queues
            ? co_await ExecForeachPackedTail(stmt, ctx, arena, kRest)
            : co_await ExecForeachQueueLevels(
                  stmt, ctx, arena, kRest, ElementQueueOrDefault(*q, p, arena));
    if (ClassifyLoopBodyResult(result) != LoopAction::kKeepLooping)
      co_return result;
  }
  co_return StmtResult::kDone;
}

static ExecTask ExecForeachAssocLevel(const Stmt* stmt, SimContext& ctx,
                                      Arena& arena,
                                      const ForeachLevelVars& levels,
                                      const AssocArrayObject* aa) {
  const ForeachLevelVars kRest{.vars = levels.vars.subspan(1),
                               .shape = levels.shape};
  if (levels.vars.front() == nullptr)
    co_return co_await ExecForeachPackedTail(stmt, ctx, arena, kRest);
  const std::vector<Logic4Vec> kKeys = AssocIndexValues(aa, arena);
  for (size_t k = 0; k < kKeys.size() && !ctx.StopRequested(); ++k) {
    levels.vars.front()->value = kKeys[k];
    auto result = co_await ExecForeachPackedTail(stmt, ctx, arena, kRest);
    if (ClassifyLoopBodyResult(result) != LoopAction::kKeepLooping)
      co_return result;
  }
  co_return StmtResult::kDone;
}

static ExecTask ExecForeachFixedElement(const Stmt* stmt, SimContext& ctx,
                                        Arena& arena,
                                        std::span<Variable* const> vars,
                                        const QueueObject* element) {
  co_return co_await ExecForeachQueueLevels(
      stmt, ctx, arena, {.vars = vars, .shape = element->element_shape},
      element);
}

static ExecTask ExecForeachDims(const Stmt* stmt, SimContext& ctx, Arena& arena,
                                const ForeachSetup& setup, bool labeled) {
  ctx.PushScope();
  std::vector<Variable*> vars = CreateForeachDimVars(setup.dims, ctx);
  std::vector<Variable*> element_vars =
      CreateForeachElementVars(setup.levels, ctx);
  uint64_t total = ForeachCombinationCount(setup.dims);
  for (uint64_t n = 0; n < total && ProcessGoesOn(ctx); ++n) {
    SetForeachDimVars(setup.dims, vars, n, arena);
    auto result = element_vars.empty()
                      ? co_await ExecStmt(stmt->body, ctx, arena)
                      : co_await ExecForeachFixedElement(
                            stmt, ctx, arena, element_vars,
                            ForeachFixedElementQueue(setup.levels, vars, ctx));
    auto action = ClassifyLoopBodyResult(result);
    if (action == LoopAction::kBreakLoop) break;
    if (action == LoopAction::kPropagate) {
      if (LoopDisableTargetsOwnLabel(stmt, result, labeled, ctx)) break;
      TeardownForeachScopes(stmt, ctx, labeled);
      co_return result;
    }
  }
  TeardownForeachScopes(stmt, ctx, labeled);
  co_return StmtResult::kDone;
}

static ExecTask ExecForeachElementLevels(const Stmt* stmt, SimContext& ctx,
                                         Arena& arena,
                                         const ForeachElementDim& inner,
                                         ForeachElement element) {
  const ForeachLevelVars kLevels{.vars = inner.vars, .shape = inner.shape};
  if (element.assoc != nullptr) {
    co_return co_await ExecForeachAssocLevel(stmt, ctx, arena, kLevels,
                                             element.assoc);
  }
  if (element.queue == nullptr)
    co_return co_await ExecForeachPackedTail(stmt, ctx, arena, kLevels);
  co_return co_await ExecForeachQueueLevels(stmt, ctx, arena, kLevels,
                                            element.queue);
}

ExecTask ExecForeach(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  bool labeled = !stmt->label.empty();
  EnterLoopLabelScope(stmt, ctx, labeled);
  ForeachSetup setup = ComputeForeachSetup(stmt, ctx, arena);
  if (setup.bail) {
    ExitLoopLabelScope(stmt, ctx, labeled);
    co_return StmtResult::kDone;
  }
  if (!setup.dims.empty()) {
    co_return co_await ExecForeachDims(stmt, ctx, arena, setup, labeled);
  }
  uint32_t size = setup.size;
  std::string_view iter_name = ForeachIterName(stmt);

  ctx.PushScope();
  Variable* iter_var = CreateForeachIterVar(iter_name, setup, ctx);
  ForeachElementDim inner = ForeachElementDimOf(stmt, setup.aa, ctx, arena);

  if (inner.skips_first) size = 1;
  for (uint32_t i = 0; i < size && !ctx.StopRequested(); ++i) {
    SetForeachIterVar(iter_var, setup, i, arena);
    auto result = inner.vars.empty()
                      ? co_await ExecStmt(stmt->body, ctx, arena)
                      : co_await ExecForeachElementLevels(
                            stmt, ctx, arena, inner,
                            ForeachElementAt(inner, setup.keys, i, arena));
    auto action = ClassifyLoopBodyResult(result);
    if (action == LoopAction::kBreakLoop) break;
    if (action == LoopAction::kPropagate) {
      if (LoopDisableTargetsOwnLabel(stmt, result, labeled, ctx)) break;
      TeardownForeachScopes(stmt, ctx, labeled);
      co_return result;
    }
  }

  TeardownForeachScopes(stmt, ctx, labeled);
  co_return StmtResult::kDone;
}

bool CurrentProcessEnded(const SimContext& ctx) {
  const Process* cur = ctx.CurrentProcess();
  return cur != nullptr && !cur->active;
}

bool ProcessGoesOn(const SimContext& ctx) {
  return !ctx.StopRequested() && !CurrentProcessEnded(ctx);
}

}  // namespace delta
