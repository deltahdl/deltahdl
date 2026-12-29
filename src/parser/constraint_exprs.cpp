#include "parser/constraint_exprs.h"

#include <functional>
#include <vector>

#include "parser/ast_class.h"
#include "parser/ast_expr.h"

namespace delta {

void ForEachDistExpr(const std::vector<ConstraintDistRef>& refs,
                     const std::function<void(const Expr*)>& fn) {
  for (const ConstraintDistRef& ref : refs) {
    fn(ref.target);
    for (const ConstraintDistItem& item : ref.items) {
      for (const Expr* e :
           {item.value, item.lo, item.hi, item.tolerance, item.weight})
        fn(e);
    }
  }
}

void ForEachConstraintExpr(const ClassMember& block,
                           const std::function<void(const Expr*)>& fn) {
  for (const Expr* relation : block.constraint_exprs) fn(relation);
  for (const Expr* relation : block.constraint_soft_exprs) fn(relation);
  ForEachDistExpr(block.constraint_dist_refs, fn);
  ForEachDistExpr(block.constraint_soft_dist_refs, fn);
  for (const ConstraintDisableSoftRef& directive :
       block.constraint_disable_soft_refs) {
    fn(directive.condition);
  }
  for (const ConstraintForeachRef& loop : block.constraint_foreach_refs) {
    for (const Expr* relation : loop.body) fn(relation);
  }
  for (const std::vector<Expr*>& group : block.constraint_unique_refs) {
    for (const Expr* member : group) fn(member);
  }
}

}  // namespace delta
