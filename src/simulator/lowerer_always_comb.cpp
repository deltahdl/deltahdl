#include "simulator/lowerer_always_comb.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "elaborator/sensitivity.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/awaiters.h"
#include "simulator/clocking.h"
#include "simulator/eval_function_hier.h"
#include "simulator/expr_walk.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/stmt_exec_internal.h"
#include "simulator/variable.h"

namespace delta {

static void CollectOutputActualsOfCall(const Expr* call, SimContext& ctx,
                                       std::unordered_set<std::string>& out) {
  const ModuleItem* fn = FindSubroutineTarget(call, ctx, ctx.GetArena()).func;
  if (!fn) return;
  size_t n = std::min(call->args.size(), fn->func_args.size());
  for (size_t i = 0; i < n; ++i) {
    if (fn->func_args[i].direction != Direction::kOutput) continue;
    const Expr* a = call->args[i];
    while (a && a->kind == ExprKind::kSelect && a->base) a = a->base;
    if (a && a->kind == ExprKind::kIdentifier && !a->text.empty())
      out.insert(std::string(a->text));
  }
}

static void CollectCallOutputActuals(const Expr* expr, SimContext& ctx,
                                     std::unordered_set<std::string>& out) {
  if (!expr) return;
  if (expr->kind == ExprKind::kCall && !expr->callee.empty())
    CollectOutputActualsOfCall(expr, ctx, out);
  CollectCallOutputActuals(expr->lhs, ctx, out);
  CollectCallOutputActuals(expr->rhs, ctx, out);
  CollectCallOutputActuals(expr->condition, ctx, out);
  CollectCallOutputActuals(expr->true_expr, ctx, out);
  CollectCallOutputActuals(expr->false_expr, ctx, out);
  CollectCallOutputActuals(expr->base, ctx, out);
  CollectCallOutputActuals(expr->index, ctx, out);
  for (auto* arg : expr->args) CollectCallOutputActuals(arg, ctx, out);
  for (auto* elem : expr->elements) CollectCallOutputActuals(elem, ctx, out);
}

static void CollectCallOutputActuals(const Stmt* stmt, SimContext& ctx,
                                     std::unordered_set<std::string>& out) {
  if (!stmt) return;
  CollectCallOutputActuals(stmt->condition, ctx, out);
  CollectCallOutputActuals(stmt->rhs, ctx, out);
  CollectCallOutputActuals(stmt->expr, ctx, out);
  CollectCallOutputActuals(stmt->for_cond, ctx, out);
  CollectCallOutputActuals(stmt->assert_expr, ctx, out);
  for (auto* s : stmt->stmts) CollectCallOutputActuals(s, ctx, out);
  CollectCallOutputActuals(stmt->then_branch, ctx, out);
  CollectCallOutputActuals(stmt->else_branch, ctx, out);
  CollectCallOutputActuals(stmt->for_body, ctx, out);
  for (auto* fi : stmt->for_inits) CollectCallOutputActuals(fi, ctx, out);
  for (auto* fs : stmt->for_steps) CollectCallOutputActuals(fs, ctx, out);
  CollectCallOutputActuals(stmt->body, ctx, out);
  for (auto* s : stmt->fork_stmts) CollectCallOutputActuals(s, ctx, out);
  for (const auto& ci : stmt->case_items)
    CollectCallOutputActuals(ci.body, ctx, out);
}

static void AppendElementNames(const ArrayInfo& info, size_t d,
                               const std::string& prefix, Arena& arena,
                               std::vector<std::string_view>& out) {
  bool single = info.dim_sizes.empty();
  if (d == (single ? 1 : info.dim_sizes.size())) {
    out.emplace_back(arena.AllocString(prefix.data(), prefix.size()),
                     prefix.size());
    return;
  }
  uint32_t lo = single ? info.lo : info.dim_los[d];
  uint32_t size = single ? info.size : info.dim_sizes[d];
  for (uint32_t i = 0; i < size; ++i) {
    AppendElementNames(info, d + 1, prefix + "[" + std::to_string(lo + i) + "]",
                       arena, out);
  }
}

std::vector<std::string_view> UnpackedElementNames(std::string_view name,
                                                   SimContext& ctx) {
  std::vector<std::string_view> names;
  const ArrayInfo* info = ctx.FindArrayInfo(name);
  if (info == nullptr || info->is_dynamic || info->is_queue) return names;
  AppendElementNames(*info, 0, std::string(name), ctx.GetArena(), names);
  return names;
}

static std::string ClockvarSampleName(std::string_view name, SimContext& ctx) {
  const ClockingManager* mgr = ctx.GetClockingManager();
  const size_t kDot = name.rfind('.');
  if (mgr == nullptr || kDot == std::string_view::npos) return {};
  const ClockingBlock* block = mgr->FindInScope(name.substr(0, kDot), ctx);
  const std::string_view kSignal = name.substr(kDot + 1);
  if (block == nullptr || mgr->FindBlockSignal(*block, kSignal) == nullptr) {
    return {};
  }
  return ClockingManager::SampleVariableName(block->name, kSignal);
}

static bool NamesAClockingBlock(std::string_view name, SimContext& ctx) {
  const ClockingManager* mgr = ctx.GetClockingManager();
  const Variable* var = mgr != nullptr ? ctx.FindVariable(name) : nullptr;
  return var != nullptr && mgr->IsBlockEventVar(var);
}

static std::vector<std::string_view> ListedNames(
    const std::unordered_set<std::string>& reads, SimContext& ctx) {
  std::vector<std::string_view> names;
  names.reserve(reads.size());
  for (const std::string& read : reads) {
    if (NamesAClockingBlock(read, ctx)) continue;
    const std::string kSample = ClockvarSampleName(read, ctx);
    const std::string& listed = kSample.empty() ? read : kSample;
    names.emplace_back(ctx.GetArena().AllocString(listed.data(), listed.size()),
                       listed.size());
    std::vector<std::string_view> elements = UnpackedElementNames(read, ctx);
    names.insert(names.end(), elements.begin(), elements.end());
  }
  std::ranges::sort(names);
  names.erase(std::ranges::unique(names).begin(), names.end());
  return names;
}

std::vector<std::string_view> WatchedNames(
    const std::unordered_set<std::string>& reads, SimContext& ctx) {
  std::vector<std::string_view> names = ListedNames(reads, ctx);
  DropUnwatchableNames(ctx, names);
  return names;
}

static void CollectBodyPathReads(const Stmt* body, SimContext& ctx,
                                 std::unordered_set<std::string>& reads) {
  ForEachStmtReadExpr(
      body, [&](const Expr* e) { CollectInstancePathReads(e, ctx, reads); });
}

static void CollectCalledFunctions(const Stmt* body, SimContext& ctx,
                                   std::vector<const ModuleItem*>& called) {
  ForEachStmtReadExpr(body, [&](const Expr* read) {
    ForEachSubExpr(read, [&](const Expr* e) {
      if (e->kind != ExprKind::kCall || e->callee.empty()) return;
      const ModuleItem* func =
          FindSubroutineTarget(e, ctx, ctx.GetArena()).func;
      if (func == nullptr || func->kind != ModuleItemKind::kFunctionDecl ||
          std::ranges::find(called, func) != called.end()) {
        return;
      }
      called.push_back(func);
    });
  });
}

static void CollectCombPathReads(const Stmt* body, SimContext& ctx,
                                 std::unordered_set<std::string>& reads) {
  CollectBodyPathReads(body, ctx, reads);
  std::vector<const ModuleItem*> called;
  CollectCalledFunctions(body, ctx, called);
  for (size_t i = 0; i < called.size(); ++i) {
    const std::vector<Stmt*>& stmts = called[i]->func_body_stmts;
    for (const Stmt* s : stmts) {
      CollectBodyPathReads(s, ctx, reads);
      CollectCalledFunctions(s, ctx, called);
    }
  }
}

std::vector<EventExpr> ImplicitListEvents(const Stmt* body,
                                          const std::vector<EventExpr>& sens,
                                          SimContext& ctx, Arena& arena) {
  std::unordered_set<std::string> reads;
  for (const EventExpr& ev : sens) reads.insert(std::string(ev.signal->text));
  CollectBodyPathReads(body, ctx, reads);
  const std::vector<std::string_view> kNames = ListedNames(reads, ctx);
  std::vector<EventExpr> events;
  events.reserve(kNames.size());
  for (std::string_view name : kNames) {
    auto* signal = arena.Create<Expr>();
    signal->kind = ExprKind::kIdentifier;
    signal->text = name;
    events.push_back({Edge::kNone, signal});
  }
  return events;
}

std::vector<std::string_view> AlwaysCombWatchedNames(
    const Stmt* body, const std::vector<EventExpr>& sens, SimContext& ctx) {
  std::unordered_set<std::string> call_outputs;
  CollectCallOutputActuals(body, ctx, call_outputs);
  std::unordered_set<std::string> reads;
  for (const auto& ev : sens) {
    if (!ev.signal || ev.signal->text.empty()) continue;
    if (call_outputs.count(std::string(ev.signal->text)) != 0) continue;
    if (!ctx.GetVariableClassType(ev.signal->text).empty()) continue;
    reads.insert(std::string(ev.signal->text));
  }
  CollectCombPathReads(body, ctx, reads);
  return WatchedNames(reads, ctx);
}

}  // namespace delta
