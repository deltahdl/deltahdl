#pragma once

#include "elaborator/scoped_array_shape.h"
#include "parser/ast_expr.h"

namespace delta {

template <typename Names>
Names WithoutIterator(const Names& names, const Expr& host) {
  Names outside = names;
  outside.erase(NameGiven(host, 0, "item"));
  return outside;
}

}  // namespace delta
