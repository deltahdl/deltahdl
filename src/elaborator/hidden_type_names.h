#pragma once

#include <string_view>
#include <unordered_map>

namespace delta {

class Arena;
class TypeDefinitions;
class TypeNameWalk;
struct NameScope;

using ScopeNames = std::unordered_map<const NameScope*, std::string_view>;

void NameHiddenTypes(const TypeDefinitions& definitions, TypeNameWalk& walk,
                     const ScopeNames& names, Arena& arena);

}  // namespace delta
