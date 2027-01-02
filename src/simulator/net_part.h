#pragma once

#include "parser/ast_expr.h"
#include "simulator/net.h"

namespace delta {

class SimContext;

struct NamedNetPart {
  Net* net = nullptr;
  bool is_part = false;
};

NamedNetPart NetPartNamedBy(const Expr& target, SimContext& ctx);

}  // namespace delta
