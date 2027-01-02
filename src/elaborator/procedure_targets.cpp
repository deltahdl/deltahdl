#include "elaborator/procedure_targets.h"

#include <algorithm>
#include <cstddef>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/sensitivity.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

std::size_t PushForHeaderLocals(const Stmt* stmt,
                                std::vector<std::string_view>& locals) {
  if (stmt->kind != StmtKind::kFor) return 0;
  std::size_t pushed = 0;
  for (std::size_t k = 0; k < stmt->for_inits.size(); ++k) {
    if (stmt->for_init_types[k].kind == DataTypeKind::kImplicit) continue;
    locals.push_back(stmt->for_inits[k]->lhs->text);
    ++pushed;
  }
  return pushed;
}

std::size_t PushBlockLocals(const Stmt* stmt,
                            std::vector<std::string_view>& locals) {
  if (stmt->kind != StmtKind::kBlock && stmt->kind != StmtKind::kFork) return 0;
  std::size_t pushed = 0;
  for (const auto* item : stmt->stmts) {
    if (item->kind != StmtKind::kVarDecl) continue;
    locals.push_back(item->var_name);
    ++pushed;
  }
  return pushed;
}

bool IsDeclaredLocal(std::string_view prefix,
                     const std::vector<std::string_view>& locals) {
  std::string_view base = prefix.substr(0, prefix.find_first_of(".["));
  return std::ranges::find(locals, base) != locals.end();
}

void TakeTarget(const Expr* target, const TargetWalk& walk,
                const std::vector<std::string_view>& locals) {
  if (const std::vector<Expr*>* parts = PartsOfTarget(*target)) {
    for (const Expr* part : *parts) TakeTarget(part, walk, locals);
    return;
  }
  const std::string kPrefix = walk.prefix_of(target);
  if (!kPrefix.empty() && !IsDeclaredLocal(kPrefix, locals))
    walk.take(kPrefix, target);
}

void WalkTargets(const Stmt* stmt, const TargetWalk& walk,
                 std::vector<std::string_view>& locals) {
  if (!stmt) return;
  if (stmt->kind == StmtKind::kBlockingAssign ||
      stmt->kind == StmtKind::kNonblockingAssign ||
      stmt->kind == StmtKind::kAssign) {
    TakeTarget(stmt->lhs, walk, locals);
  }
  std::size_t pushed = PushForHeaderLocals(stmt, locals);
  pushed += PushBlockLocals(stmt, locals);
  ForEachChildStmt(stmt,
                   [&](Stmt* const& sub) { WalkTargets(sub, walk, locals); });
  locals.resize(locals.size() - pushed);
}

struct FoundCall {
  const Expr* name;
  const ModuleItem* from;
};

const Expr* NameEnabledBy(const Stmt& stmt) {
  if (stmt.kind != StmtKind::kExprStmt) return nullptr;
  const ExprKind kKind = stmt.expr->kind;
  return kKind == ExprKind::kIdentifier || kKind == ExprKind::kMemberAccess
             ? stmt.expr
             : nullptr;
}

void CollectCallsInExpr(const Expr* expr, const ModuleItem* from,
                        std::vector<FoundCall>& out) {
  if (!expr) return;
  if (expr->kind == ExprKind::kCall && expr->lhs != nullptr)
    out.push_back({expr->lhs, from});
  ForEachExprChild(
      expr, [&](const Expr* child) { CollectCallsInExpr(child, from, out); });
}

void CollectCallsInStmt(const Stmt* stmt, const ModuleItem* from,
                        std::vector<FoundCall>& out) {
  if (!stmt) return;
  if (const Expr* name = NameEnabledBy(*stmt)) out.push_back({name, from});
  ForEachChildExpr(stmt,
                   [&](Expr* const& e) { CollectCallsInExpr(e, from, out); });
  ForEachChildStmt(
      stmt, [&](Stmt* const& sub) { CollectCallsInStmt(sub, from, out); });
}

void CollectCallsIn(const ModuleItem& item, const ModuleItem* from,
                    std::vector<FoundCall>& out) {
  CollectCallsInStmt(item.body, from, out);
  for (const Stmt* stmt : item.func_body_stmts)
    CollectCallsInStmt(stmt, from, out);
}

std::vector<std::string_view> FunctionOwnNames(const ModuleItem& func) {
  std::vector<std::string_view> names{func.name};
  for (const FunctionArg& arg : func.func_args) names.push_back(arg.name);
  for (const Stmt* s : func.func_body_stmts) {
    if (s->kind == StmtKind::kVarDecl) names.push_back(s->var_name);
  }
  return names;
}

}  // namespace

const std::vector<Expr*>* PartsOfTarget(const Expr& target) {
  return target.kind == ExprKind::kConcatenation ||
                 target.kind == ExprKind::kAssignmentPattern ||
                 target.kind == ExprKind::kStreamingConcat
             ? &target.elements
             : nullptr;
}

void ForEachTargetIn(const Stmt* body, const TargetWalk& walk) {
  std::vector<std::string_view> locals;
  WalkTargets(body, walk, locals);
}

void ForEachTargetOfSubroutine(const ModuleItem& subroutine,
                               const TargetWalk& walk) {
  std::vector<std::string_view> locals = FunctionOwnNames(subroutine);
  for (const Stmt* stmt : subroutine.func_body_stmts)
    WalkTargets(stmt, walk, locals);
}

void ForEachCalledFrom(const ModuleItem& item, const CalledFinder& find,
                       const CalledSink& take) {
  std::vector<FoundCall> pending;
  CollectCallsIn(item, nullptr, pending);
  std::unordered_set<const ModuleItem*> visited;
  while (!pending.empty()) {
    const FoundCall kFound = pending.back();
    pending.pop_back();
    const ModuleItem* called = find(*kFound.name, kFound.from);
    if (called == nullptr || !visited.insert(called).second) continue;
    take(*called);
    CollectCallsIn(*called, called, pending);
  }
}

}  // namespace delta
