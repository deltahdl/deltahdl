#pragma once

#include <vector>

#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

struct CalledName {
  const Expr* name = nullptr;
  const ModuleItem* from = nullptr;
  const Expr* call = nullptr;
  bool is_operand = false;
};

bool SelectsMember(const Expr& name);

bool IsBareName(const Expr& name);

std::vector<CalledName> CalledNamesIn(const ModuleItem& item,
                                      const ModuleItem* from);

std::vector<CalledName> CalledNamesOf(const Expr& expr, const ModuleItem* from);

std::vector<const Expr*> OmittedDefaults(const Expr* call,
                                         const ModuleItem& callee);

}  // namespace delta
