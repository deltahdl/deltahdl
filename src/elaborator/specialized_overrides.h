#pragma once

#include <vector>

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct ConstantsOfDesign;
struct RtlirModule;

void ReportSpecializedOverrides(const CompilationUnit& unit,
                                const std::vector<RtlirModule*>& tops,
                                const ConstantsOfDesign& constants,
                                DiagEngine& diag);

}  // namespace delta
