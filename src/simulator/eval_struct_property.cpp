#include "simulator/eval_struct_property.h"

#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/struct_string_member.h"

namespace delta {

static bool IsTwoStateScalarKind(DataTypeKind kind) {
  switch (kind) {
    case DataTypeKind::kBit:
    case DataTypeKind::kByte:
    case DataTypeKind::kShortint:
    case DataTypeKind::kInt:
    case DataTypeKind::kLongint:
      return true;
    default:
      return false;
  }
}

static bool IsRealKind(DataTypeKind kind) {
  return kind == DataTypeKind::kReal || kind == DataTypeKind::kShortreal ||
         kind == DataTypeKind::kRealtime;
}

Logic4Vec TypedMemberValue(Logic4Vec slice, DataTypeKind kind, bool is_signed,
                           Arena& arena) {
  slice = MemberValueOf(slice, kind, arena);
  if (kind == DataTypeKind::kString || kind == DataTypeKind::kEvent)
    return slice;
  if (IsTwoStateScalarKind(kind)) {
    for (uint32_t i = 0; i < slice.nwords; ++i) {
      slice.words[i].aval &= ~slice.words[i].bval;
      slice.words[i].bval = 0;
    }
  }
  slice.is_real = IsRealKind(kind);
  slice.is_signed = is_signed;
  return slice;
}

Logic4Vec ReadMemberBits(const Logic4Vec& bits, const StructFieldInfo& field,
                         Arena& arena) {
  return TypedMemberValue(bits, StoredMemberKind(field), field.is_signed,
                          arena);
}

Logic4Vec ExtractStructField(const Logic4Vec& value, const StructTypeInfo* info,
                             std::string_view field, Arena& arena) {
  uint32_t bit_offset = 0;
  const StructFieldInfo* f = ResolveStructField(info, field, &bit_offset);
  if (f == nullptr) return MakeLogic4Vec(arena, 1);
  return ReadMemberBits(ExtractBitField(arena, value, bit_offset, f->width), *f,
                        arena);
}

const StructFieldInfo* StructMemberOfClassType(const StructTypeInfo* info,
                                               std::string_view path,
                                               SimContext& ctx,
                                               uint32_t* bit_offset) {
  const StructFieldInfo* field = ResolveStructField(info, path, bit_offset);
  if (field == nullptr || ctx.FindClassType(field->type_name) == nullptr) {
    return nullptr;
  }
  return field;
}

static DataType MemberClassType(const StructMember& m) {
  DataType type;
  type.kind = m.type_kind;
  type.type_name = m.type_name;
  type.scope_name = m.scope_name;
  type.outer_scope_names = m.outer_scope_names;
  type.type_params = m.type_params;
  type.specialized_scopes = m.specialized_scopes;
  type.scope_param_assignment_written = m.scope_param_assignment_written;
  type.param_assignment_written = m.param_assignment_written;
  return type;
}

ClassTypeInfo* StructMemberClass(const StructFieldInfo& field,
                                 SimContext& ctx) {
  ClassTypeInfo* nested =
      field.class_member != nullptr
          ? ClassAlongScopes(MemberClassType(*field.class_member), ctx,
                             ctx.GetArena())
          : nullptr;
  ClassTypeInfo* generic =
      nested != nullptr ? nested : ctx.FindClassType(field.type_name);
  if (field.class_params == nullptr) return generic;
  return OperandTypedSpecializationOf(generic, *field.class_params, ctx);
}

void VisitStructHeldObject(const Logic4Vec& value, const StructTypeInfo* info,
                           std::string_view field, SimContext& ctx,
                           const HeldObjectVisit& visit) {
  for (size_t dot = field.find('.'); dot != std::string_view::npos;
       dot = field.find('.', dot + 1)) {
    uint32_t bit_offset = 0;
    const StructFieldInfo* member =
        StructMemberOfClassType(info, field.substr(0, dot), ctx, &bit_offset);
    if (member == nullptr) continue;
    Logic4Vec handle =
        ExtractBitField(ctx.GetArena(), value, bit_offset, member->width);
    ClassObject* obj = ctx.GetClassObject(handle.ToUint64());
    if (obj != nullptr)
      visit(obj, StructMemberClass(*member, ctx), field.substr(dot + 1));
    return;
  }
}

std::optional<Logic4Vec> StructMemberObjectRead(const Logic4Vec& value,
                                                const StructTypeInfo* info,
                                                std::string_view field,
                                                SimContext& ctx, Arena& arena) {
  std::optional<Logic4Vec> read;
  VisitStructHeldObject(
      value, info, field, ctx,
      [&](ClassObject* obj, ClassTypeInfo* type, std::string_view rest) {
        read = ResolveClassFieldChain(obj, type, rest, ctx, arena);
      });
  return read;
}

static const StructTypeInfo* PropertyStructOf(const ClassTypeInfo* type,
                                              std::string_view name,
                                              SimContext& ctx) {
  const ClassTypeInfo::PropertyInfo* prop = type->FindProperty(name);
  return prop != nullptr ? ctx.FindStructType(prop->type_name) : nullptr;
}

const StructTypeInfo* LayoutBehindAHandle(const Expr* property,
                                          SimContext& ctx) {
  const ClassTypeInfo* held = DeclaredClassOfHandle(property->lhs, ctx);
  return held != nullptr ? PropertyStructOf(held, property->rhs->text, ctx)
                         : nullptr;
}

const StructFieldInfo* PropertyMemberBehindAHandle(const Expr* access,
                                                   SimContext& ctx) {
  std::string path(access->rhs->text);
  for (const Expr* at = access->lhs;
       at->kind == ExprKind::kMemberAccess && !at->is_scope_resolution;
       at = at->lhs) {
    if (const StructTypeInfo* info = LayoutBehindAHandle(at, ctx)) {
      uint32_t offset = 0;
      return ResolveStructField(info, path, &offset);
    }
    path = std::format("{}.{}", at->rhs->text, path);
  }
  return nullptr;
}

bool TryImplicitThisHandleMember(std::string_view base_name,
                                 std::string_view field_name, SimContext& ctx,
                                 Arena& arena, Logic4Vec& out) {
  auto* self = ctx.CurrentThis();
  if (self == nullptr) return false;
  const ClassTypeInfo* enclosing = ctx.CurrentMethodClass();
  Logic4Vec held = enclosing != nullptr
                       ? self->GetPropertyForType(base_name, enclosing, arena)
                       : self->GetProperty(base_name, arena);
  std::string path = std::string(base_name) + "." + std::string(field_name);
  PropertyFieldWindow window = ResolveClassPropertyField(
      enclosing != nullptr ? enclosing : self->type, path, ctx);
  if (window.valid) {
    out = ReadMemberBits(
        ExtractBitField(arena, held, window.bit_offset, window.width),
        *window.member, arena);
    return true;
  }
  if (auto read = StructMemberObjectRead(
          held,
          PropertyStructOf(enclosing != nullptr ? enclosing : self->type,
                           base_name, ctx),
          field_name, ctx, arena)) {
    out = *read;
    return true;
  }
  auto* obj = ctx.GetClassObject(held.ToUint64());
  if (obj == nullptr) return false;
  out = ResolveClassFieldChain(obj, nullptr, field_name, ctx, arena);
  return true;
}

}  // namespace delta
