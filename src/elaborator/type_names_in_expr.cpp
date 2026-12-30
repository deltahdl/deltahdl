#include "elaborator/type_names_in_expr.h"

#include <unordered_set>

#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool IsName(const Expr& e) {
  return e.kind == ExprKind::kIdentifier ||
         (e.kind == ExprKind::kMemberAccess && e.is_scope_resolution);
}

template <typename Node, typename Type>
void VisitName(Node& name, const TypeNameVisitor<Node, Type>& visit) {
  Node* outer = nullptr;
  for (Node* part = &name; part != nullptr; part = outer) {
    outer = part->lhs;
    visit.name(*part, part != &name);
    for (Node* given : part->elements) visit.argument(given);
  }
}

template <typename Node, typename Type>
void Visit(Node* e, const TypeNameVisitor<Node, Type>& visit) {
  if (e == nullptr) return;
  if (e->type_value != nullptr) {
    visit.type(*e->type_value);
    return;
  }
  if (IsQueueDim(e)) {
    Visit<Node, Type>(e->rhs, visit);
    return;
  }
  if (IsName(*e)) {
    VisitName<Node, Type>(*e, visit);
    return;
  }
  if (e->kind == ExprKind::kMemberAccess) {
    if (e->lhs->kind != ExprKind::kIdentifier) Visit<Node, Type>(e->lhs, visit);
    return;
  }
  if (e->kind == ExprKind::kCast && !e->text.empty()) {
    visit.name(*e, false);
    Visit<Node, Type>(e->lhs, visit);
    return;
  }
  ForEachExprChild(e, [&](Node* child) { Visit<Node, Type>(child, visit); });
}

bool RandomizesAnObject(const Expr& e) {
  return e.kind == ExprKind::kCall && e.lhs != nullptr &&
         e.lhs->kind == ExprKind::kMemberAccess &&
         !e.lhs->is_scope_resolution && e.lhs->rhs->text == "randomize";
}

}  // namespace

void KeepPartsNamedIn(const Expr& e, std::unordered_set<const Expr*>& parts) {
  if (e.kind == ExprKind::kTagged || e.kind == ExprKind::kMemberAccess)
    parts.insert(e.rhs);
  if (e.with_expr != nullptr || RandomizesAnObject(e))
    parts.insert(e.args.begin(), e.args.end());
}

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
