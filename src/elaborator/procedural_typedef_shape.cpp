#include "elaborator/procedural_typedef_shape.h"

#include <optional>
#include <string>
#include <string_view>

#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

std::optional<SpecializedClassType> ClassScopedShape(
    const DataType& type, const ProceduralTypeScope& scope) {
  return SpecializeClassScopedType(type, scope.unit, scope.module_scope,
                                   scope.typedefs, scope.arena);
}

std::optional<SpecializedClassType> NamedShape(
    const DataType& type, const ProceduralTypeScope& scope) {
  auto spec = ClassScopedShape(type, scope);
  if (spec.has_value()) {
    if (spec->unpacked_dims.empty()) return std::nullopt;
    return spec;
  }
  const std::string kKey = TypeChainKey(type);
  auto base = scope.typedefs.find(kKey);
  auto dims = scope.td_dims.find(kKey);
  if (base == scope.typedefs.end() || dims == scope.td_dims.end())
    return std::nullopt;
  return SpecializedClassType{base->second, dims->second};
}

bool OwnerDeclares(const DataType& owned, const ProceduralTypeScope& scope) {
  return scope.typedefs.contains(TypeChainKey(owned));
}

const ModuleItem* MemberTypedef(const ClassDecl& cls, std::string_view name) {
  for (const ClassMember* member : cls.members) {
    if (member->kind == ClassMemberKind::kTypedef && member->name == name)
      return member->typedef_item;
  }
  return nullptr;
}

std::optional<SpecializedClassType> ItemShape(const ModuleItem& td) {
  if (td.unpacked_dims.empty()) return std::nullopt;
  return SpecializedClassType{td.typedef_type, td.unpacked_dims};
}

std::optional<std::optional<SpecializedClassType>> OwnerShape(
    const DataType& type, std::string_view owner,
    const ProceduralTypeScope& scope) {
  DataType owned = type;
  owned.scope_name = owner;
  if (owner.empty() || !OwnerDeclares(owned, scope)) return std::nullopt;
  return NamedShape(owned, scope);
}

std::optional<std::optional<SpecializedClassType>> ClassChainShape(
    const DataType& type, const ProceduralTypeScope& scope) {
  for (const ClassDecl* cls = scope.cls; cls != nullptr;
       cls = FindBaseClass(cls, scope.unit)) {
    const ModuleItem* td = MemberTypedef(*cls, type.type_name);
    if (td != nullptr && !cls->params.empty()) return ItemShape(*td);
    if (auto shape = OwnerShape(type, cls->name, scope)) return shape;
    if (td != nullptr) return ItemShape(*td);
  }
  return std::nullopt;
}

}  // namespace

std::optional<SpecializedClassType> ArrayTypedefShape(
    const DataType& type, const ProceduralTypeScope& scope) {
  if (!type.scope_name.empty()) return NamedShape(type, scope);
  if (auto shape = ClassChainShape(type, scope)) return *shape;
  if (scope.enclosing != nullptr)
    return ArrayTypedefShape(type, *scope.enclosing);
  if (auto shape = OwnerShape(type, scope.package, scope)) return *shape;
  return NamedShape(type, scope);
}

}  // namespace delta
