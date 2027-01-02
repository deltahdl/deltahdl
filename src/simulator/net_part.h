#pragma once

#include "parser/ast_expr.h"
#include "simulator/net.h"

namespace delta {

class SimContext;

struct NetPart {
  Net* net = nullptr;
  bool is_part = false;
};

NetPart NetPartNamedBy(const Expr& target, SimContext& ctx);

}  // namespace delta
