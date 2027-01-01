#pragma once

#include <cstdint>
#include <optional>

#include "elaborator/expression_self_type.h"
#include "parser/ast_expr.h"

namespace delta {

struct OperandBits {
  uint64_t low = 0;
  uint64_t width = 0;
};

const Expr* RootOfOperand(const Expr* operand);

std::optional<OperandBits> BitsOfOperand(const Expr* operand,
                                         const ExprTypeScope& types);

}  // namespace delta
