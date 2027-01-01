#pragma once

#include <string_view>
#include <vector>

#include "parser/ast_expr.h"

namespace delta {

std::vector<std::string_view> ObjectsNamedIn(const Expr* port_expr);

}  // namespace delta
