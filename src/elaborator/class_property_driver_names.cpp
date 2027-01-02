#include "elaborator/class_property_driver_names.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/operand_bits.h"
#include "elaborator/outer_part.h"
#include "elaborator/storage_shape.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

ClassPropertyDriverNames::ClassPropertyDriverNames(
    ClassOfType class_of, TypeOfProperty property_type,
    const ClassPropertyTables& tables)
    : class_of_(std::move(class_of)),
      property_type_(std::move(property_type)),
      tables_(tables) {}

std::optional<ClassPropertyDriverNames::ScopedProperty>
ClassPropertyDriverNames::ClassScopedProperty(const Expr* target) {
  for (const Expr* at = target; at != RootOfOperand(target);
       at = at->kind == ExprKind::kSelect ? at->base : at->lhs) {
    if (at->kind == ExprKind::kSelect || !at->is_scope_resolution) continue;
    const std::optional<ClassSpecialization> kHandle =
        class_of_(spelled_.emplace_back(TypeSpelledBy(at->lhs)));
    if (kHandle) return ScopedProperty{.access = at, .handle = *kHandle};
  }
  return std::nullopt;
}

std::optional<std::string> ClassPropertyDriverNames::OwnerOf(
    ClassSpecialization owner, std::string_view property) {
  const OwnedMember kOwned =
      FindMemberAndOwner(owner.cls, property, tables_.unit);
  while (kOwned.owner != nullptr && owner.cls != kOwned.owner &&
         owner.args != nullptr) {
    owner = {FindBaseClass(owner.cls, tables_.unit),
             SpecializedExtendsArguments(owner, tables_.scope, tables_.typedefs,
                                         tables_.arena)};
  }
  if (kOwned.owner == nullptr || owner.args == nullptr) return std::nullopt;
  return tables_.names.NameOf(owner, tables_.scope, tables_.typedefs);
}

std::string ClassPropertyDriverNames::WrittenPrefix(const Expr* target) const {
  return LongestStaticPrefix(target, tables_.scope);
}

bool ClassPropertyDriverNames::IsObject(const Expr& prefix) const {
  if (prefix.kind != ExprKind::kMemberAccess || prefix.is_scope_resolution)
    return prefix.kind != ExprKind::kSelect;
  const std::optional<UnpackedArrayType> kHolder =
      ExprSelfArrayType(prefix.lhs, tables_.types);
  return kHolder && class_of_(kHolder->element);
}

const Expr* ClassPropertyDriverNames::ObjectIn(const Expr* target) const {
  while (!IsObject(*target))
    target = target->kind == ExprKind::kSelect ? target->base : target->lhs;
  return target;
}

std::string ClassPropertyDriverNames::PartOfObject(
    std::string_view steps, const UnpackedArrayType& object) const {
  return PartByStorage(steps,
                       StorageOf(object, {.tables = *tables_.types.array_tables,
                                          .constants = tables_.types.constants,
                                          .arena = tables_.arena}));
}

std::string ClassPropertyDriverNames::PartPrefix(const Expr* target) const {
  std::string written = WrittenPrefix(target);
  const Expr* object = ObjectIn(target);
  const std::size_t kName = WrittenPrefix(object).size();
  if (kName == written.size()) return written;
  const std::optional<UnpackedArrayType> kObject =
      ExprSelfArrayType(object, tables_.types);
  if (!kObject) return written;
  return written.substr(0, kName) +
         PartOfObject(std::string_view(written).substr(kName), *kObject);
}

std::string ClassPropertyDriverNames::DriverPrefix(const Expr* target) {
  std::string part = PartPrefix(target);
  const std::optional<ScopedProperty> kProperty = ClassScopedProperty(target);
  if (!kProperty) return part;
  const std::optional<std::string> kOwner =
      OwnerOf(kProperty->handle, kProperty->access->rhs->text);
  return kOwner ? *kOwner +
                      part.substr(WrittenPrefix(kProperty->access->lhs).size())
                : part;
}

static std::optional<DeclaredValue> ValueOfObject(const Expr& object,
                                                  const ExprTypeScope& types) {
  if (object.kind == ExprKind::kIdentifier) {
    return object.scope_prefix.empty()
               ? types.value_named(object.text)
               : types.scoped_value(object.scope_prefix, object.text);
  }
  return object.is_scope_resolution
             ? types.scoped_value(object.lhs->text, object.rhs->text)
             : std::nullopt;
}

OuterPart ClassPropertyDriverNames::PartOfOuterVariable(
    const Expr* target) const {
  const Expr* object = ObjectIn(target);
  const std::optional<DeclaredValue> kValue =
      ValueOfObject(*object, tables_.types);
  if (!kValue || kValue->outer_item == nullptr ||
      kValue->outer_item->kind != ModuleItemKind::kVarDecl)
    return {};
  return {.variable = kValue->outer_item,
          .element = std::string(kValue->outer_item->name) +
                     PartPrefix(target).substr(WrittenPrefix(object).size())};
}

std::optional<std::string> ClassPropertyDriverNames::StaticPart(
    const ClassSpecialization& handle, std::string_view element) {
  const std::size_t kEnd =
      std::min(element.find_first_of(".["), element.size());
  const std::string_view kProperty = element.substr(0, kEnd);
  const std::optional<std::string> kOwner = OwnerOf(handle, kProperty);
  if (!kOwner) return std::nullopt;
  return std::format(
      "{}.{}{}", *kOwner, kProperty,
      PartOfObject(
          element.substr(kEnd),
          property_type_(handle, kProperty).value_or(UnpackedArrayType{})));
}

}  // namespace delta
