#pragma once

#include "elaborator/type_name_paths.h"

namespace delta {

class Arena;
class TypeDefinitions;
class TypeNameWalk;

void NameHiddenTypes(const TypeDefinitions& definitions, TypeNameWalk& walk,
                     const ScopeNames& names, Arena& arena);

}  // namespace delta
