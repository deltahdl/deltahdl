#pragma once

#include <vector>

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct RtlirModule;

void ReportUnlikeStructureAssignments(const CompilationUnit& unit,
                                      const std::vector<RtlirModule*>& tops,
                                      DiagEngine& diag);

}  // namespace delta
