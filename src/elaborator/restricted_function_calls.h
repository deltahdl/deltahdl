#pragma once

#include <vector>

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct InstanceScope;
struct ModuleDecl;

void ReportRestrictedCallsInElement(
    const ModuleDecl& decl, const CompilationUnit& unit,
    const std::vector<InstanceScope>& instance_path, DiagEngine& diag);

void ReportRestrictedCallsOutsideElements(const CompilationUnit& unit,
                                          DiagEngine& diag);

}  // namespace delta
