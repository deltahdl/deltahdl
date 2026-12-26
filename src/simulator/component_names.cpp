#include "simulator/component_names.h"

#include "parser/ast_expr.h"
#include "simulator/expr_walk.h"

namespace delta {

static bool HoldsAPath(const Expr* expr) {
  bool holds = false;
  ForEachEvaluatedSubExpr(expr, [&holds](const Expr* e) {
    holds = holds ||
            (e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution);
  });
  return holds;
}

static bool HasNoOperands(const Expr* expr) {
  switch (expr->kind) {
    case ExprKind::kIntegerLiteral:
    case ExprKind::kRealLiteral:
    case ExprKind::kTimeLiteral:
    case ExprKind::kStringLiteral:
    case ExprKind::kUnbasedUnsizedLiteral:
      return true;
    default:
      return expr->kind == ExprKind::kIdentifier &&
             !NamesStorageKey(expr->text);
  }
}

bool ComponentNames::LeavesAPathToName(const Expr* expr) {
  if (expr == nullptr || HasNoOperands(expr)) return false;
  auto [it, added] = facts_.try_emplace(expr);
  if (added) {
    it->second = {.leaves_a_path = HoldsAPath(expr), .written = expr};
  }
  return it->second.leaves_a_path;
}

const Expr* ComponentNames::AsWritten(const Expr* expr) const {
  auto it = facts_.find(expr);
  return it != facts_.end() ? it->second.written : expr;
}

void ComponentNames::NoteCopy(const Expr* copy, const Expr* written,
                              Naming naming) {
  facts_[copy] = {.leaves_a_path = naming == Naming::kAhead,
                  .written = AsWritten(written)};
}

}  // namespace delta
