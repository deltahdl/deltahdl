#pragma once

#include <vector>

#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

struct CalledName {
  const Expr* name = nullptr;
  const ModuleItem* from = nullptr;
  bool is_operand = false;
};

bool SelectsMember(const Expr& name);

bool IsBareName(const Expr& name);

std::vector<CalledName> CalledNamesIn(const ModuleItem& item,
                                      const ModuleItem* from);

}  // namespace delta
