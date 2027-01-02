#pragma once

#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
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

const ModuleItem* OuterSubroutineCalledBy(const ModuleItem& caller,
                                          const Expr& call,
                                          const OuterNames& names);

const ModuleItem* OuterSubroutineCalledIn(const RtlirModule& mod,
                                          const GenBlockPrefixes& blocks,
                                          const Expr& call,
                                          const OuterNames& names);

}  // namespace delta
