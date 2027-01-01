#pragma once

#include <cstdint>
#include <functional>
#include <optional>
#include <string_view>

#include "common/types.h"
#include "parser/ast_type.h"

namespace delta {

class Arena;
class SimContext;
struct ClassObject;
struct ClassTypeInfo;
struct Expr;
struct StructFieldInfo;
struct StructTypeInfo;

Logic4Vec TypedMemberValue(Logic4Vec slice, DataTypeKind kind, bool is_signed,
                           Arena& arena);

Logic4Vec ReadMemberBits(const Logic4Vec& bits, const StructFieldInfo& field,
                         Arena& arena);

Logic4Vec ExtractStructField(const Logic4Vec& value, const StructTypeInfo* info,
                             std::string_view field, Arena& arena);

const StructFieldInfo* StructMemberOfClassType(const StructTypeInfo* info,
                                               std::string_view path,
                                               SimContext& ctx,
                                               uint32_t* bit_offset);

ClassTypeInfo* StructMemberClass(const StructFieldInfo& field, SimContext& ctx);

using HeldObjectVisit = std::function<void(
    ClassObject* obj, ClassTypeInfo* type, std::string_view rest)>;

void VisitStructHeldObject(const Logic4Vec& value, const StructTypeInfo* info,
                           std::string_view field, SimContext& ctx,
                           const HeldObjectVisit& visit);

std::optional<Logic4Vec> StructMemberObjectRead(const Logic4Vec& value,
                                                const StructTypeInfo* info,
                                                std::string_view field,
                                                SimContext& ctx, Arena& arena);

const StructTypeInfo* LayoutBehindAHandle(const Expr* property,
                                          SimContext& ctx);

const StructFieldInfo* PropertyMemberBehindAHandle(const Expr* access,
                                                   SimContext& ctx);

bool TryImplicitThisHandleMember(std::string_view base_name,
                                 std::string_view field_name, SimContext& ctx,
                                 Arena& arena, Logic4Vec& out);

}  // namespace delta
