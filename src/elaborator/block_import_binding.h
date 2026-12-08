#pragma once

namespace delta {

class Arena;
struct CompilationUnit;

void BindBlockImports(const CompilationUnit& unit, Arena& arena);

}  // namespace delta
