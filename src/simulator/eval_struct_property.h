#pragma once

#include <cstdint>
#include <optional>
#include <string_view>

#include "common/types.h"
#include "parser/ast_type.h"

namespace delta {

class Arena;
class SimContext;
struct ClassTypeInfo;
struct StructFieldInfo;
struct StructTypeInfo;

Logic4Vec TypedMemberValue(Logic4Vec slice, DataTypeKind kind, bool is_signed,
                           Arena& arena);

Logic4Vec ExtractStructField(const Logic4Vec& value, const StructTypeInfo* info,
                             std::string_view field, Arena& arena);

const StructFieldInfo* StructMemberOfClassType(const StructTypeInfo* info,
                                               std::string_view path,
                                               SimContext& ctx,
                                               uint32_t* bit_offset);

ClassTypeInfo* StructMemberClass(const StructFieldInfo& field, SimContext& ctx);

std::optional<Logic4Vec> StructMemberObjectRead(const Logic4Vec& value,
                                                const StructTypeInfo* info,
                                                std::string_view field,
                                                SimContext& ctx, Arena& arena);

bool TryImplicitThisHandleMember(std::string_view base_name,
                                 std::string_view field_name, SimContext& ctx,
                                 Arena& arena, Logic4Vec& out);

}  // namespace delta
