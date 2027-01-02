#pragma once

#include <vector>

#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

struct OuterNames {
  const CompilationUnit& unit;
  ProvidedNameCache& provided;
};

const PackageDecl* PackageHolding(const CompilationUnit& unit,
                                  const ModuleItem& item);

FoundName NameImportedBy(const std::vector<ModuleItem*>& items,
                         const Expr& name, const OuterNames& names);

const ModuleItem* CalleeOutside(const Expr& name, const ModuleItem* caller,
                                const OuterNames& names);

}  // namespace delta
