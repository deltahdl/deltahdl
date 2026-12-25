#pragma once

#include <functional>
#include <string_view>

#include "common/diagnostic.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"

namespace delta {

void ReportDataUsedAboveItsDeclaration(
    const ModuleDecl& decl, const CompilationUnit& unit,
    ProvidedNameCache& provided,
    const std::function<bool(std::string_view)>& enclosing, DiagEngine& diag);

void ReportDataUsedAboveItsDeclaration(const CompilationUnit& unit,
                                       ProvidedNameCache& provided,
                                       DiagEngine& diag);

}  // namespace delta
