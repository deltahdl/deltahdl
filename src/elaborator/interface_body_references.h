#pragma once

#include <string_view>
#include <unordered_set>

#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

const Expr& PathStart(const Expr& path);

bool ExprRefersOutsideInterface(
    const Expr* e, const std::unordered_set<std::string_view>& declared);

bool BodyRefersOutsideInterface(
    const ModuleDecl* iface, const std::unordered_set<std::string_view>& local);

}  // namespace delta
