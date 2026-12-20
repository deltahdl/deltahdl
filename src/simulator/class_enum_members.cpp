#include "simulator/class_enum_members.h"

#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <utility>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {

static const DataType* DeclaredEnumOf(const ClassTypeInfo* info,
                                      const ClassMember* member,
                                      std::string& key) {
  const DataType* type = nullptr;
  if (member->kind == ClassMemberKind::kProperty &&
      member->data_type.kind == DataTypeKind::kEnum) {
    type = &member->data_type;
    key = ClassInlineEnumKey(info->name, member->name);
  } else if (member->kind == ClassMemberKind::kTypedef &&
             member->typedef_item != nullptr) {
    type = &member->typedef_item->typedef_type;
    key = std::string(info->name) + "::" + std::string(member->name);
  }
  return type != nullptr && !type->enum_members.empty() ? type : nullptr;
}

namespace {

struct ClassEnumScope {
  ClassTypeInfo* info;
  const ScopeMap& constants;
};

}  // namespace

static void CollectEnumMembers(const ClassEnumScope& scope,
                               const DataType& decl_type, std::string key,
                               SimContext& ctx, Arena& arena) {
  ClassTypeInfo* info = scope.info;
  EnumTypeInfo type;
  type.type_name = *arena.Create<std::string>(std::move(key));
  type.width =
      EvalTypeWidth(EnumArrayElement(decl_type), TypedefMap{}, scope.constants);
  type.is_4state = Is4stateType(decl_type, TypedefMap{});
  type.is_signed = IsSignedType(decl_type, TypedefMap{});
  type.is_reference = TakesTheTypeOfAnExpression(decl_type);
  for (const RtlirEnumMember& m :
       FoldEnumMembers(decl_type.enum_members, scope.constants, arena)) {
    EnumMemberInfo member = EnumMemberInfoOf(m, type.width, ctx, arena);
    type.members.push_back(member);
    if (type.is_reference) continue;
    info->enum_members[std::string(m.name)] = member.value;
    info->enum_literal_shapes[std::string(m.name)] = {
        type.width, type.is_signed, member.xz};
  }
  ctx.RegisterEnumType(type.type_name, type);
}

static const DataType* DeclaredTypeOf(const ClassMember& member) {
  if (member.kind == ClassMemberKind::kProperty) return &member.data_type;
  if (member.kind == ClassMemberKind::kTypedef &&
      member.typedef_item != nullptr)
    return &member.typedef_item->typedef_type;
  return nullptr;
}

static void CollectStructureEnumMembers(const ClassEnumScope& scope,
                                        const ClassMember& member,
                                        SimContext& ctx, Arena& arena) {
  const DataType* type = DeclaredTypeOf(member);
  if (type == nullptr || type->struct_members.empty()) return;
  ForEachEnumTypeIn(*type, [&](std::string_view path, const DataType& found) {
    CollectEnumMembers(
        scope, found,
        std::format("{}::{}.{}", scope.info->name, member.name, path), ctx,
        arena);
  });
}

void CollectClassEnumMembers(ClassTypeInfo* info, const ClassDecl* cls,
                             const ScopeMap& scope, SimContext& ctx,
                             Arena& arena) {
  const ClassEnumScope kScope{info, scope};
  for (std::size_t i = 0; i < cls->param_types.size(); ++i) {
    if (cls->param_types[i].enum_members.empty()) continue;
    CollectEnumMembers(
        kScope, cls->param_types[i],
        std::string(info->name) + "::" + std::string(cls->params[i].first), ctx,
        arena);
  }
  for (const auto* member : cls->members) {
    std::string key;
    const DataType* decl_type = DeclaredEnumOf(info, member, key);
    if (decl_type != nullptr)
      CollectEnumMembers(kScope, *decl_type, std::move(key), ctx, arena);
    CollectStructureEnumMembers(kScope, *member, ctx, arena);
  }
}

}  // namespace delta
