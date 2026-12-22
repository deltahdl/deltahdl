#pragma once

#include <cstdint>

namespace delta {

struct Expr;

enum class Parentheses : uint8_t {
  kDistinguish,
  kIgnore,
};

bool SameExpression(const Expr* a, const Expr* b, Parentheses parentheses);

}  // namespace delta
