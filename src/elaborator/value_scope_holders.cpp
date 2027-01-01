#include <optional>
#include <string_view>

#include "elaborator/std_package.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

const GivenSpecialization& ValueScopes::Keep(
    const GivenSpecialization& written) const {
  return *written_specializations_.insert(written).first;
}

const GivenSpecialization* NearestOf(const NameScope& place,
                                     const GivenSpecialization* within) {
  while (within != nullptr && within->members != &place &&
         (place.header_of == nullptr || within->members->outer != &place)) {
    within = within->within;
  }
  return within;
}

GivenSpecialization WrittenIn(const NameScope& members,
                              const ScopedValue& value) {
  return {.given = value.given,
          .given_in = value.given_in,
          .members = &members,
          .within = value.within};
}

const GivenSpecialization& ValueScopes::KeepInside(
    const GivenSpecialization* inner, const GivenSpecialization& holder) const {
  if (inner == nullptr) return Keep(holder);
  GivenSpecialization held = *inner;
  held.within = &KeepInside(inner->within, holder);
  return Keep(held);
}

void ValueScopes::HandOnGiven(const GivenSpecialization& holder,
                              const RtlirModule* instance,
                              ScopedValue& value) const {
  if (value.given != nullptr || value.where != holder.members) {
    value.within = &KeepInside(value.within, holder);
    return;
  }
  value.given = holder.given;
  value.given_in = holder.given_in;
  value.instance = instance;
  value.within = holder.within;
}

ScopedValue ValueScopes::ObjectDeclaring(const ScopedValue& object,
                                         std::string_view name) const {
  ScopedValue at = object;
  BaseClassClimb climb;
  const NameScope* members = &MembersOf(at);
  while (!climb.NeverEnds(*members)) {
    if (members->names.contains(name)) return at;
    ScopedValue base = BaseValueOf(*members);
    if (base.cls == nullptr) return object;
    base.instance = at.instance;
    base.within = &Keep(WrittenIn(*members, at));
    at = base;
    members = &MembersOf(at);
  }
  return object;
}

void ValueScopes::HandOnGivenOfObject(const ScopedValue& object,
                                      std::string_view name,
                                      ScopedValue& value) const {
  if (object.cls == nullptr) return;
  const ScopedValue kDeclaring = ObjectDeclaring(object, name);
  HandOnGiven(WrittenIn(MembersOf(kDeclaring), kDeclaring), object.instance,
              value);
}

std::optional<ScopedValue> ValueScopes::IndexTypeOf(
    const Expr& dim, const NameScope& where) const {
  const auto [kAt, kFresh] = index_types_.try_emplace(&dim);
  if (kFresh) kAt->second = IndexDimType(&dim);
  if (!kAt->second) return std::nullopt;
  const DataType& index = *kAt->second;
  if (index.kind == DataTypeKind::kNamed &&
      !StdPackageMemberNamed(index.type_name)) {
    const SymbolKind kKind = FindQualified(index, where).kind;
    if (kKind != SymbolKind::kType && kKind != SymbolKind::kClass)
      return std::nullopt;
  }
  return TypeOf(index, where);
}

ScopedValue ValueScopes::TypeStandingIn(
    const DataType& type, const NameScope& scope,
    const GivenSpecialization* within) const {
  ScopedValue value = TypeOf(type, scope);
  const GivenSpecialization* around = NearestOf(scope, within);
  if (around != nullptr) HandOnGiven(*around, nullptr, value);
  return value;
}

}  // namespace delta
