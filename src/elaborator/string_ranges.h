#pragma once

namespace delta {

class DiagEngine;
struct CompilationUnit;

void ReportRangesOfStrings(const CompilationUnit& unit, DiagEngine& diag);

}  // namespace delta
