#pragma once

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct ModuleDecl;

void ReportRestrictedCallsInElement(const ModuleDecl& decl,
                                    const CompilationUnit& unit,
                                    DiagEngine& diag);

void ReportRestrictedCallsOutsideElements(const CompilationUnit& unit,
                                          DiagEngine& diag);

}  // namespace delta
