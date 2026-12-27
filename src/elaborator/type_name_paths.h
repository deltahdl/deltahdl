#pragma once

#include <string_view>
#include <unordered_map>
#include <vector>

#include "parser/ast_type.h"

namespace delta {

class Arena;
struct NameScope;
struct NamedType;

using ScopeNames = std::unordered_map<const NameScope*, std::string_view>;

std::vector<std::string_view> PathTo(const NamedType& named,
                                     const ScopeNames& names);

void PutBeforeName(const std::vector<std::string_view>& path, DataType& type);

void GiveMemberType(StructMember& member, const DataType& type, Arena& arena);

}  // namespace delta
