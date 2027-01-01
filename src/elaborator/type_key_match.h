#pragma once

#include <span>
#include <string_view>

#include "elaborator/const_eval.h"
#include "elaborator/type_eval.h"
#include "parser/ast_type.h"

namespace delta {

bool IsTypeKey(std::string_view key, const TypedefMap& typedefs);

bool TypeKeyMatchesType(std::string_view key, const DataType& type,
                        const TypedefMap& typedefs, const ScopeMap& constants);

bool TypeKeysCoverType(std::span<const std::string_view> keys,
                       const DataType& type, const TypedefMap& typedefs,
                       const ScopeMap& constants);

bool TypeKeysCoverMember(std::span<const std::string_view> keys,
                         const StructMember& member, const TypedefMap& typedefs,
                         const ScopeMap& constants);

}  // namespace delta
