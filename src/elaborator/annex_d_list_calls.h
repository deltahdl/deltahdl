#pragma once

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct RtlirDesign;

void ReportMalformedListCalls(const RtlirDesign& design,
                              const CompilationUnit& unit, DiagEngine& diag);

}  // namespace delta
