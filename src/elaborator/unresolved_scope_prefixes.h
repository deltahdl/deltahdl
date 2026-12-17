#pragma once

namespace delta {

struct CompilationUnit;
class DiagEngine;

void ReportUnresolvedScopePrefixes(const CompilationUnit& unit,
                                   DiagEngine& diag);

}  // namespace delta
