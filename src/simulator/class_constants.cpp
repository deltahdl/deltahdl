#include "simulator/class_constants.h"

#include <cstddef>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/evaluation.h"

namespace delta {

namespace {

void AddHeldConstant(const ClassTypeInfo& cls, std::string_view name,
                     ScopeMap& scope) {
  const Logic4Vec& value = cls.static_properties.at(std::string(name));
  if (value.is_real || !value.IsKnown()) return;
  scope[name] = SelectBoundValue(value);
}

void AddHeldConstants(const ClassTypeInfo& cls, ScopeMap& scope) {
  if (cls.parent != nullptr) AddHeldConstants(*cls.parent, scope);
  const ClassDecl& decl = *cls.decl;
  for (const auto& [kName, kDefault] : decl.params) {
    if (!decl.type_param_names.contains(kName))
      AddHeldConstant(cls, kName, scope);
  }
  for (const ClassMember* member : decl.members) {
    if (member->is_param) AddHeldConstant(cls, member->name, scope);
  }
  ForEachEnumTypeOfClass(decl, BindingLabelsIn(scope));
}

void AddBodyConstants(const ClassDecl& decl, ScopeMap& scope) {
  const EnumTypeVisitor kBindLabels = BindingLabelsIn(scope);
  for (const ClassMember* member : decl.members) {
    ForEachEnumTypeOfMember(*member, kBindLabels);
    if (!member->is_param) continue;
    if (const auto kValue = ConstEvalInt(member->init_expr, scope))
      scope[member->name] = *kValue;
  }
}

}  // namespace

ScopeMap ConstantsOfDeclaration(const ClassTypeInfo& cls,
                                const ScopeMap& around) {
  ScopeMap scope = around;
  if (cls.parent != nullptr) AddHeldConstants(*cls.parent, scope);
  const EnumTypeVisitor kBindLabels = BindingLabelsIn(scope);
  const ClassDecl& decl = *cls.decl;
  for (std::size_t i = 0; i < decl.params.size(); ++i) {
    ForEachEnumTypeIn(decl.param_types[i], kBindLabels);
    const auto& [kName, kDefault] = decl.params[i];
    if (kDefault == nullptr) continue;
    if (const auto kValue = ConstEvalInt(kDefault, scope))
      scope[kName] = *kValue;
  }
  AddBodyConstants(decl, scope);
  return scope;
}

ScopeMap ConstantsOfSpecialization(const ClassTypeInfo& spec,
                                   const ParamValues& values) {
  ScopeMap scope;
  if (spec.unit_constants != nullptr) scope = *spec.unit_constants;
  if (spec.parent != nullptr) AddHeldConstants(*spec.parent, scope);
  for (const auto& [kName, kValue] : values)
    scope[kName] = SelectBoundValue(kValue);
  const EnumTypeVisitor kBindLabels = BindingLabelsIn(scope);
  for (const DataType& type : spec.decl->param_types)
    ForEachEnumTypeIn(type, kBindLabels);
  AddBodyConstants(*spec.decl, scope);
  return scope;
}

const ScopeMap& ConstantsAroundNestedClass(const ClassTypeInfo& outer,
                                           Arena& arena) {
  auto* scope = arena.Create<ScopeMap>(*outer.unit_constants);
  AddHeldConstants(outer, *scope);
  return *scope;
}

}  // namespace delta
