#include <algorithm>
#include <cstddef>
#include <format>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/assertion_rules.h"
#include "elaborator/attached_call_target.h"
#include "elaborator/checker_actual_rules.h"
#include "elaborator/checker_procedure_rules.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/net_data_type.h"
#include "elaborator/procedural_names.h"
#include "elaborator/property_rewrite.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/sequence_bound_actuals.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

using SequenceDeclMap = std::unordered_map<std::string_view, const ModuleItem*>;

static void CheckSequenceActualArgCount(Stmt* s, const Expr* call,
                                        const ModuleItem* decl,
                                        DiagEngine& diag) {
  if (!call->arg_names.empty()) return;
  for (const auto* a : call->args) {
    if (!a) return;
  }
  if (call->args.size() > decl->prop_formals.size()) {
    diag.Error(s->range.start,
               "sequence instance provides more actual arguments than the "
               "sequence has formal arguments",
               Subclause("16.8"));
  }
}

struct SequenceEventCtx {
  const SequenceDeclMap& seq_decls;
  const std::unordered_set<std::string_view>& automatic_names;
  DiagEngine& diag;
};

static std::string_view NameAlone(const Expr& signal) {
  if (signal.kind == ExprKind::kCall) return signal.callee;
  const bool kIsBare =
      signal.kind == ExprKind::kIdentifier && signal.scope_prefix.empty();
  return kIsBare ? signal.text : std::string_view{};
}

static void MarkSequenceEvent(Stmt* s, EventExpr& ev,
                              const SequenceEventCtx& ctx) {
  const auto kDecl = ctx.seq_decls.find(NameAlone(*ev.signal));
  if (kDecl == ctx.seq_decls.end()) return;
  ev.is_sequence_event = true;

  if (std::ranges::any_of(ev.signal->args, [&](const Expr* a) {
        return ExprMentionsAny(a, ctx.automatic_names);
      })) {
    ctx.diag.Error(s->range.start,
                   "sequence event arguments shall not reference "
                   "automatic variables",
                   Subclause("9.4.2.4"));
  }
  if (ev.signal->kind == ExprKind::kCall) {
    CheckSequenceActualArgCount(s, ev.signal, kDecl->second, ctx.diag);
  }
}

static void MarkSequenceEventsOf(const Stmt& s, const ProceduralNames& names,
                                 const SequenceEventCtx& ctx) {
  if (s.kind != StmtKind::kEventControl) return;
  auto& control = const_cast<Stmt&>(s);
  for (EventExpr& ev : control.events) {
    if (names.locals.contains(NameAlone(*ev.signal))) continue;
    MarkSequenceEvent(&control, ev, ctx);
  }
}

static void CollectAutomaticVarNames(
    const Stmt* s, bool automatic_by_default,
    std::unordered_set<std::string_view>& out) {
  if (!s) return;
  if (s->kind == StmtKind::kVarDecl &&
      (s->var_is_automatic || (automatic_by_default && !s->var_is_static))) {
    out.insert(s->var_name);
  }
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    CollectAutomaticVarNames(sub, automatic_by_default, out);
  });
}

std::unordered_set<std::string_view> CollectItemAutomaticVarNames(
    const ModuleItem* item) {
  bool routine_is_automatic = (item->kind == ModuleItemKind::kTaskDecl ||
                               item->kind == ModuleItemKind::kFunctionDecl) &&
                              item->is_automatic;
  std::unordered_set<std::string_view> auto_vars;
  if (routine_is_automatic) {
    for (const auto& fa : item->func_args) auto_vars.insert(fa.name);
  }
  CollectAutomaticVarNames(item->body, routine_is_automatic, auto_vars);
  for (const auto* st : item->func_body_stmts) {
    CollectAutomaticVarNames(st, routine_is_automatic, auto_vars);
  }
  return auto_vars;
}

static void WalkItemForSequenceEvents(const ModuleItem* item,
                                      const SequenceDeclMap& seq_decls,
                                      DiagEngine& diag) {
  if (item->kind != ModuleItemKind::kTaskDecl &&
      !IsProceduralItemKind(item->kind)) {
    return;
  }
  const std::unordered_set<std::string_view> kAutomaticNames =
      CollectItemAutomaticVarNames(item);
  const SequenceEventCtx kCtx{seq_decls, kAutomaticNames, diag};
  ProceduralNames arguments;
  for (const FunctionArg& arg : item->func_args) {
    arguments.DeclareVariable(arg.name);
  }
  const NamedStmtVisitor kMark = [&kCtx](const Stmt& s,
                                         const ProceduralNames& names) {
    MarkSequenceEventsOf(s, names, kCtx);
  };
  ForEachStmtWithNames(item->func_body_stmts, arguments, kMark);
  ForEachStmtWithNames(item->body, arguments, kMark);
}

static void MarkSequenceClockEvents(
    std::vector<EventExpr>& clock,
    const std::unordered_set<std::string_view>& seq_names) {
  for (EventExpr& ev : clock) {
    if (ev.signal->kind == ExprKind::kIdentifier &&
        seq_names.contains(NameAlone(*ev.signal))) {
      ev.is_sequence_event = true;
    }
  }
}

static bool IsSequenceOutsideGenerateBlocks(const RtlirModule& mod,
                                            const ModuleItem* decl) {
  return std::ranges::find(mod.sequence_decls, decl) !=
             mod.sequence_decls.end() &&
         std::ranges::any_of(mod.assertion_item_decls,
                             [decl](const RtlirAssertionItemDecl& own) {
                               return own.item == decl &&
                                      own.gen_block_path.empty();
                             });
}

void MarkSequenceEventsOfProcedures(RtlirModule& mod, size_t first,
                                    const PropertyRegistry& registry) {
  for (size_t i = first; i < mod.processes.size(); ++i) {
    if (mod.processes[i].is_concurrent_clocked) continue;
    for (EventExpr& ev : mod.processes[i].sensitivity) {
      ev.is_sequence_event =
          ev.signal->kind == ExprKind::kIdentifier &&
          ev.signal->scope_prefix.empty() &&
          IsSequenceOutsideGenerateBlocks(mod, registry.FindVisible(ev.signal));
    }
  }
}

void Elaborator::CheckSequenceActuals(const std::vector<ModuleItem*>& items,
                                      const RtlirModule& mod,
                                      const ScopeMap& constants) {
  const BoundActualScope kScope{
      .mod = mod, .blocks = gen_prefix_scopes_, .constants = constants};
  RecordVaryingDefaults(items, kScope, varying_defaults_);
  ReportSequenceActuals(items, kScope, property_registry_, varying_defaults_,
                        diag_);
}

void Elaborator::ValidateSequenceEventArgs(const ModuleDecl* decl,
                                           RtlirModule* mod) {
  ValidateAssertionRules(decl, property_registry_, diag_);
  const ScopeMap kParams = BuildConstantScope(mod);
  ValidateAssertionExprRules(ModuleInUnit{*decl, *unit_}, mod, kParams,
                             property_registry_, diag_);
  std::unordered_set<std::string_view> unbounded;
  for (const auto& param : mod->params) {
    if (param.is_unbounded) unbounded.insert(param.name);
  }
  ValidateAssertionBoundRules(decl, kParams, unbounded, diag_);
  RecordUnitVaryingDefaults(*unit_, cu_param_scope_, varying_defaults_);
  CheckSequenceActuals(decl->items, *mod, kParams);
  ValidateAssertionContextRules(decl, mod, property_registry_, diag_);
  ValidateLocalVariableFlow(decl, diag_);
  ValidateCheckerFormalDefaults(decl, diag_);
  const TypeShapeTables kShapeTables{typedefs_, td_array_dims_, class_names_};
  ValidateCheckerInterfaceFormals(decl, unit_, kShapeTables, diag_);
  ValidateCheckerEnclosingRefs(decl, kShapeTables, func_decls_, diag_);
  if (sequence_names_.empty()) return;
  SequenceDeclMap seq_decls;
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kSequenceDecl) {
      seq_decls[item->name] = item;
    }
  }
  for (const auto* item : decl->items) {
    WalkItemForSequenceEvents(item, seq_decls, diag_);
  }
  for (RtlirProcess& proc : mod->processes) {
    MarkSequenceClockEvents(proc.sensitivity, sequence_names_);
    if (proc.is_concurrent_clocked) {
      MarkSequenceClockEvents(proc.body->assert_clock, sequence_names_);
    }
  }
}

static bool IsSingleSubroutineCall(const Stmt* action) {
  if (action->kind == StmtKind::kNull) return true;
  return SubroutineCallOfStmt(action) != nullptr;
}

static bool ContainsPostponedIllegalStmt(const Stmt* s) {
  if (!s) return false;
  switch (s->kind) {
    case StmtKind::kBlockingAssign:
    case StmtKind::kNonblockingAssign:
    case StmtKind::kAssign:
    case StmtKind::kDeassign:
    case StmtKind::kForce:
    case StmtKind::kRelease:
    case StmtKind::kEventTrigger:
    case StmtKind::kNbEventTrigger:
    case StmtKind::kDelay:
    case StmtKind::kEventControl:
    case StmtKind::kWait:
    case StmtKind::kCycleDelay:
      return true;
    default:
      break;
  }
  bool found = false;
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    if (found) return;
    found = ContainsPostponedIllegalStmt(sub);
  });
  return found;
}

static bool CalleeBodyHasPostponedIllegal(const ModuleItem* callee) {
  return std::ranges::any_of(callee->func_body_stmts,
                             ContainsPostponedIllegalStmt);
}

using DeferredSubroutineMap =
    std::unordered_map<std::string_view, const ModuleItem*>;

static void CheckFinalDeferredCallee(const Stmt* action,
                                     const DeferredSubroutineMap& subs,
                                     DiagEngine& diag) {
  const Expr* call = SubroutineCallOfStmt(action);
  if (call == nullptr || call->kind != ExprKind::kCall) return;
  auto it = subs.find(call->callee);
  if (it == subs.end()) return;
  if (CalleeBodyHasPostponedIllegal(it->second)) {
    diag.Warning(action->range.start,
                 std::format("final deferred assertion calls '{}', whose body "
                             "contains statements not legally callable in the "
                             "Postponed region (§4.4.2.9)",
                             call->callee),
                 Subclause("16.4"));
  }
}

static void CheckDeferredRefActual(
    const Expr* a, const FunctionArg& formal,
    const std::unordered_set<std::string_view>& auto_vars, DiagEngine& diag) {
  if (!a) return;
  if (a->kind == ExprKind::kMemberAccess) {
    diag.Error(a->range.start,
               std::format("cannot pass dynamic variable as actual for "
                           "ref{} formal '{}' in deferred-assertion call",
                           formal.is_const ? " const" : "", formal.name),
               Subclause("16.4"));
    return;
  }
  if (a->kind == ExprKind::kIdentifier &&
      auto_vars.find(a->text) != auto_vars.end()) {
    diag.Error(a->range.start,
               std::format("cannot pass automatic variable as actual "
                           "for ref{} formal '{}' in deferred-assertion call",
                           formal.is_const ? " const" : "", formal.name),
               Subclause("16.4"));
  }
}

static void CheckDeferredCallRefArgs(
    const Stmt* action, const DeferredSubroutineMap& subs,
    const std::unordered_set<std::string_view>& auto_vars, DiagEngine& diag) {
  const Expr* call = SubroutineCallOfStmt(action);
  if (call == nullptr || call->kind != ExprKind::kCall) return;
  auto it = subs.find(call->callee);
  if (it == subs.end()) return;
  const auto& formals = it->second->func_args;
  const auto& actuals = call->args;
  size_t n = std::min(formals.size(), actuals.size());
  for (size_t i = 0; i < n; ++i) {
    if (formals[i].direction != Direction::kRef) continue;
    CheckDeferredRefActual(actuals[i], formals[i], auto_vars, diag);
  }
}

static void CheckDeferredActionStmt(
    const Stmt* s, const DeferredSubroutineMap& subs,
    const std::unordered_set<std::string_view>& auto_vars, DiagEngine& diag) {
  if (!s->is_deferred) return;
  if (s->assert_pass_stmt && !IsSingleSubroutineCall(s->assert_pass_stmt)) {
    diag.Error(s->assert_pass_stmt->range.start,
               "deferred assertion pass action shall be a single "
               "subroutine call",
               Subclause("16.4"));
  }
  if (s->assert_fail_stmt && !IsSingleSubroutineCall(s->assert_fail_stmt)) {
    diag.Error(s->assert_fail_stmt->range.start,
               "deferred assertion fail action shall be a single "
               "subroutine call",
               Subclause("16.4"));
  }

  if (s->is_final_deferred) {
    CheckFinalDeferredCallee(s->assert_pass_stmt, subs, diag);
    CheckFinalDeferredCallee(s->assert_fail_stmt, subs, diag);
  }

  CheckDeferredCallRefArgs(s->assert_pass_stmt, subs, auto_vars, diag);
  CheckDeferredCallRefArgs(s->assert_fail_stmt, subs, auto_vars, diag);
}

void Elaborator::WalkStmtsForDeferredActions(
    const Stmt* s, const std::unordered_set<std::string_view>& auto_vars) {
  if (!s) return;
  CheckDeferredActionStmt(s, deferred_subroutine_map_, auto_vars, diag_);
  ForEachChildStmt(s, [this, &auto_vars](Stmt* const& sub) {
    WalkStmtsForDeferredActions(sub, auto_vars);
  });
}

void Elaborator::ValidateDeferredAssertionActions(const ModuleDecl* decl) {
  deferred_subroutine_map_.clear();
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kTaskDecl ||
        item->kind == ModuleItemKind::kFunctionDecl) {
      deferred_subroutine_map_[item->name] = item;
    }
  }
  for (const auto* item : decl->items) {
    if (!item->body && item->func_body_stmts.empty()) continue;
    std::unordered_set<std::string_view> auto_vars =
        CollectItemAutomaticVarNames(item);
    WalkStmtsForDeferredActions(item->body, auto_vars);
    for (const auto* st : item->func_body_stmts) {
      WalkStmtsForDeferredActions(st, auto_vars);
    }
  }
}

}  // namespace delta
