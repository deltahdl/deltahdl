#pragma once

#include <vector>

#include "common/diagnostic.h"

namespace delta {

class Arena;
struct CompilationUnit;

void SettleTypedefNames(const std::vector<CompilationUnit*>& units,
                        Arena& arena, DiagEngine& diag);

}  // namespace delta
