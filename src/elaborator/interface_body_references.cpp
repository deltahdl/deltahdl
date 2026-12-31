#include "elaborator/interface_body_references.h"

#include <string_view>
#include <unordered_set>

#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/scoped_array_shape.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using Names = std::unordered_set<std::string_view>;

void CollectBodyNames(const Stmt* s, Names& names) {
  if (s == nullptr) return;
  names.insert(s->var_name);
  names.insert(s->label);
  names.insert(s->foreach_vars.begin(), s->foreach_vars.end());
  ForEachChildStmt(s, [&](Stmt* const& sub) { CollectBodyNames(sub, names); });
}

bool LeadsOutside(const Expr& e, const Names& declared) {
  const Expr& start = PathStart(e);
  if (start.kind != ExprKind::kIdentifier) return false;
  if (!start.scope_prefix.empty()) return start.scope_prefix == "$root";
  return e.kind == ExprKind::kMemberAccess && !declared.contains(start.text);
}

bool WithClauseRefersOutside(const Expr& e, const Names& declared) {
  if (e.with_expr == nullptr) return false;
  Names within = declared;
  within.insert(NameGiven(e, 0, "item"));
  return ExprRefersOutsideInterface(e.with_expr, within);
}

bool StmtRefersOutside(const Stmt* s, const Names& names) {
  if (s == nullptr) return false;
  for (const Expr* e : {s->lhs, s->rhs, s->expr, s->condition, s->var_init}) {
    if (ExprRefersOutsideInterface(e, names)) return true;
  }
  bool found = false;
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    found = found || StmtRefersOutside(sub, names);
  });
  return found;
}

bool ItemBodyRefersOutside(const ModuleItem* item, const Names& local) {
  Names names = local;
  for (const FunctionArg& arg : item->func_args) names.insert(arg.name);
  CollectBodyNames(item->body, names);
  for (const Stmt* s : item->func_body_stmts) CollectBodyNames(s, names);
  if (StmtRefersOutside(item->body, names)) return true;
  for (const Stmt* s : item->func_body_stmts) {
    if (StmtRefersOutside(s, names)) return true;
  }
  return false;
}

}  // namespace

const Expr& PathStart(const Expr& path) {
  const Expr* at = &path;
  while (at->kind == ExprKind::kSelect ||
         (at->kind == ExprKind::kMemberAccess && !at->is_scope_resolution)) {
    at = at->kind == ExprKind::kSelect ? at->base : at->lhs;
  }
  return *at;
}

bool ExprRefersOutsideInterface(const Expr* e, const Names& declared) {
  if (e == nullptr) return false;
  if (LeadsOutside(*e, declared) || WithClauseRefersOutside(*e, declared))
    return true;
  return AnyExprChild(e, [&](const Expr* child) {
    return child != e->with_expr && ExprRefersOutsideInterface(child, declared);
  });
}

bool BodyRefersOutsideInterface(const ModuleDecl* iface, const Names& local) {
  for (const ModuleItem* item : iface->items) {
    if (item->body == nullptr && item->func_body_stmts.empty()) continue;
    if (ItemBodyRefersOutside(item, local)) return true;
  }
  return false;
}

}  // namespace delta
