#include "elaborator/port_expression.h"

#include <string_view>
#include <vector>

#include "parser/ast_expr.h"

namespace delta {

static void AddObjectsIn(const Expr* expr,
                         std::vector<std::string_view>& names) {
  while (expr->kind == ExprKind::kSelect ||
         expr->kind == ExprKind::kMemberAccess)
    expr = expr->kind == ExprKind::kSelect ? expr->base : expr->lhs;
  if (expr->kind == ExprKind::kIdentifier) names.push_back(expr->text);
  for (const Expr* part : expr->elements) AddObjectsIn(part, names);
}

std::vector<std::string_view> ObjectsNamedIn(const Expr* port_expr) {
  std::vector<std::string_view> names;
  if (port_expr != nullptr) AddObjectsIn(port_expr, names);
  return names;
}

}  // namespace delta
