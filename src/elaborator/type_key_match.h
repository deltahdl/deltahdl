#pragma once

#include <span>
#include <string_view>

#include "elaborator/const_eval.h"
#include "elaborator/net_data_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_type.h"

namespace delta {

struct TypeKeyScope {
  TypeShapeTables types;
  const ScopeMap& constants;
};

bool IsTypeKey(std::string_view key, const TypedefMap& typedefs);

bool TypeKeyMatchesType(std::string_view key, const UnpackedArrayType& type,
                        const TypeKeyScope& scope);

UnpackedArrayType ArrayTypeOfKey(std::string_view key,
                                 const TypeShapeTables& types);

bool TypeKeyReachesType(std::string_view key, const UnpackedArrayType& type,
                        const TypeKeyScope& scope);

bool TypeKeyReachesMember(std::string_view key, const StructMember& member,
                          const TypeKeyScope& scope);

bool TypeKeysCoverType(std::span<const std::string_view> keys,
                       const UnpackedArrayType& type,
                       const TypeKeyScope& scope);

bool TypeKeysCoverMember(std::span<const std::string_view> keys,
                         const StructMember& member, const TypeKeyScope& scope);

}  // namespace delta
