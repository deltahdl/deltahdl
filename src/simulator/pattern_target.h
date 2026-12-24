#pragma once

#include <functional>

#include "common/types.h"

namespace delta {

struct Expr;
struct Stmt;
class SimContext;
class Arena;

struct PatternTargetPart {
  Expr* item;
  Logic4Vec value;
};

using PatternPartWriter = std::function<void(const PatternTargetPart&)>;

bool WritePatternTarget(const Stmt* stmt, SimContext& ctx, Arena& arena,
                        const PatternPartWriter& write);

}  // namespace delta
