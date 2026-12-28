#include "elaborator/type_names_in_expr.h"

#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool MayNameAType(const Expr& e) {
  return e.kind == ExprKind::kIdentifier ||
         (e.kind == ExprKind::kMemberAccess && e.is_scope_resolution) ||
         (e.kind == ExprKind::kCast && !e.text.empty());
}

template <typename Node, typename Type>
void Visit(Node* e, const TypeNameVisitor<Node, Type>& visit) {
  if (e == nullptr) return;
  if (e->type_value != nullptr) {
    visit.type(*e->type_value);
    return;
  }
  if (MayNameAType(*e) && visit.name(*e)) return;
  if (e->kind == ExprKind::kMemberAccess) {
    const bool kSelectsFromAnObject =
        !e->is_scope_resolution && e->lhs->kind == ExprKind::kIdentifier;
    if (!kSelectsFromAnObject) Visit<Node, Type>(e->lhs, visit);
    for (Node* given : e->elements) Visit<Node, Type>(given, visit);
    return;
  }
  ForEachExprChild(e, [&](Node* child) { Visit<Node, Type>(child, visit); });
}

}  // namespace

DataType TypeNamedByExpr(const Expr& name) {
  return name.kind == ExprKind::kCast ? TypeNameToDataType(name.text)
                                      : TypeSpelledBy(&name);
}

void VisitTypeNamesIn(
    const Expr* e, const TypeNameVisitor<const Expr, const DataType>& visit) {
  Visit(e, visit);
}

void VisitTypeNamesIn(Expr* e, const TypeNameVisitor<Expr, DataType>& visit) {
  Visit(e, visit);
}

}  // namespace delta
