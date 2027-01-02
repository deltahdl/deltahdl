#include "simulator/net_part.h"

#include <string>

#include "parser/ast_expr.h"
#include "simulator/evaluation.h"
#include "simulator/net.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign.h"

namespace delta {

static Net* NetNamedBy(const Expr& name, SimContext& ctx) {
  if (name.kind == ExprKind::kIdentifier)
    return ctx.FindNet(EnclosingScopedName(name));
  return name.kind == ExprKind::kMemberAccess ? FindHierarchicalNet(&name, ctx)
                                              : nullptr;
}

NamedNetPart NetPartNamedBy(const Expr& target, SimContext& ctx) {
  const Expr* part = &target;
  for (; part->kind == ExprKind::kSelect; part = part->base) {
    std::string name;
    if (!BuildCompoundLhsName(part, ctx, ctx.GetArena(), name)) continue;
    if (Net* element = ctx.FindNet(name))
      return {.net = element, .is_part = part != &target};
  }
  Net* net = NetNamedBy(*part, ctx);
  return {.net = net, .is_part = net != nullptr && part != &target};
}

}  // namespace delta
