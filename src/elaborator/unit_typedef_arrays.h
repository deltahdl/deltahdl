#pragma once

#include "common/arena.h"
#include "parser/ast_design.h"

namespace delta {

void AdoptUnitTypedefArrays(CompilationUnit* unit, Arena& arena);

}  // namespace delta
