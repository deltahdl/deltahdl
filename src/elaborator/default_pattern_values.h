#pragma once

#include <vector>

#include "common/diagnostic.h"

namespace delta {

struct ClassDecl;
struct ModuleDecl;
struct ModuleItem;

void CheckUntypedDefaultPatternValues(const ModuleDecl* decl, DiagEngine& diag);

void CheckUntypedDefaultPatternValuesInScope(
    const std::vector<ModuleItem*>& items,
    const std::vector<ClassDecl*>& classes, DiagEngine& diag);

}  // namespace delta
