#pragma once

#include "elaborator/type_name_paths.h"

namespace delta {

class Arena;
class TypeDefinitions;
class TypeNameWalk;
class ValueScopes;

struct NamedTypes {
  const ValueScopes& scopes;
  const TypeDefinitions& definitions;
  const ScopeNames& names;
};

void WriteOutInterfaceTypedefs(const NamedTypes& types, TypeNameWalk& walk,
                               Arena& arena);

}  // namespace delta
