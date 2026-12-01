#pragma once

#include <string>

#include "common/types.h"

namespace delta {

class Arena;
class SimContext;
struct Expr;

struct ScopeArgument {
  std::string name;
  bool from_root = false;
};

ScopeArgument ScopeArgumentOf(const Expr* e, SimContext& ctx, Arena& arena);

Logic4Vec EvalAnnexDList(const Expr* expr, SimContext& ctx, Arena& arena);

}  // namespace delta
