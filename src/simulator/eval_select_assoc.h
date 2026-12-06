#pragma once

#include <string_view>

#include "common/types.h"

namespace delta {

struct AssocArrayObject;
struct Expr;
class SimContext;
class Arena;

struct AssocElementRead {
  const Expr* select = nullptr;
  Logic4Vec key;
  std::string_view name;
};

Logic4Vec ReadAssocElement(const AssocArrayObject& aa,
                           const AssocElementRead& read, SimContext& ctx,
                           Arena& arena);

bool TryAssocSelect(const Expr* expr, SimContext& ctx, Arena& arena,
                    Logic4Vec& out);

}  // namespace delta
