#pragma once

#include <vector>

#include "elaborator/class_default_specialization.h"
#include "elaborator/subroutine_names.h"

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct ModuleDecl;

void ReportRestrictedCallsInElement(
    const ModuleDecl& decl, const CompilationUnit& unit,
    const std::vector<InstanceScope>& instance_path,
    const TypeActuals* type_actuals, DiagEngine& diag);

void ReportCallsInClassSpecializations(
    const CompilationUnit& unit,
    const std::vector<WrittenSpecialization>& specializations,
    DiagEngine& diag);

void ReportRestrictedCallsOutsideElements(const CompilationUnit& unit,
                                          DiagEngine& diag);

}  // namespace delta
