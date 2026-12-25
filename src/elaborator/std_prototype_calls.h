#pragma once

namespace delta {

class DiagEngine;
struct CompilationUnit;

void CheckStdPrototypeCalls(const CompilationUnit& unit, DiagEngine& diag);

}  // namespace delta
