#pragma once

#include <vector>

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct RtlirModule;

void CheckStdPrototypeCalls(const CompilationUnit& unit, DiagEngine& diag);

void CheckElaboratedStdPrototypeCalls(const CompilationUnit& unit,
                                      const std::vector<RtlirModule*>& tops,
                                      DiagEngine& diag);

}  // namespace delta
