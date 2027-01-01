#include "elaborator/bound_reads.h"

#include <algorithm>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

void CollectNamedRead(const Expr& name, const NameScope& scope,
                      const ValueScopes& scopes, BoundReads& reads) {
  const ValueSymbol kNamed = scopes.SymbolNamedBy(name, scope);
  if (kNamed.is_checker_formal) {
    reads.checker_formals.push_back(&name);
  } else if (kNamed.is_variable && kNamed.declared_at.IsValid() &&
             PrecedesInText(name.range.start, kNamed.declared_at) &&
             scopes.Declares(name.text, *kNamed.where->outer)) {
    CollectNamedRead(name, *kNamed.where->outer, scopes, reads);
  } else if (kNamed.is_variable) {
    reads.not_constant.push_back(&name);
  }
}

}  // namespace

bool IsScopedName(const Expr& e) {
  return e.kind == ExprKind::kIdentifier ||
         (e.kind == ExprKind::kMemberAccess && e.is_scope_resolution);
}

const std::vector<ModuleItem*>* ItemsAround(const NameScope& scope) {
  const NameScope* at = &scope;
  while (at->items == nullptr) at = at->outer;
  return at->items;
}

void CollectBoundReads(const Expr* bound, const NameScope& scope,
                       const ValueScopes& scopes, BoundReads& reads) {
  if (bound == nullptr) return;
  if (IsScopedName(*bound)) {
    CollectNamedRead(*bound, scope, scopes, reads);
    return;
  }
  if (bound->kind == ExprKind::kMemberAccess ||
      bound->kind == ExprKind::kTypeRef) {
    return;
  }
  if (bound->kind == ExprKind::kSystemCall) {
    if (IsConstantWhateverItsArguments(bound)) return;
    if (!IsConstantSysFunc(bound->callee)) reads.not_constant.push_back(bound);
  }
  ForEachExprChild(bound, [&](const Expr* child) {
    if (bound->kind == ExprKind::kCall && child == bound->lhs) return;
    if (std::ranges::contains(bound->pattern_keys, child)) return;
    CollectBoundReads(child, scope, scopes, reads);
  });
}

}  // namespace delta
