#pragma once

#include <optional>

#include "elaborator/const_eval.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/storage_shape.h"
#include "parser/ast_expr.h"

namespace delta {

const Expr* RootOfOperand(const Expr* operand);

std::optional<StoragePath> PathOfOperand(const Expr* operand,
                                         const ScopeMap& constants);

std::optional<OperandBits> BitsOfOperand(const Expr* operand,
                                         const ExprTypeScope& types);

}  // namespace delta
