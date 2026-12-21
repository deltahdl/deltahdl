#pragma once

#include <cstdint>
#include <string_view>
#include <vector>

#include "elaborator/const_eval.h"

namespace delta {

class Arena;
struct Expr;
struct InferenceFuncs;
struct Stmt;

struct StaticReadPart {
  const Expr* expr = nullptr;
  uint32_t steps = 0;
};

struct PartRead {
  std::string_view name;
  std::vector<StaticReadPart> parts;
};

std::vector<PartRead> InferPartReads(const Stmt* body,
                                     const InferenceFuncs& calls,
                                     const ScopeMap& constants, Arena& arena);

}  // namespace delta
