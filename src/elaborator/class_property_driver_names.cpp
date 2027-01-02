#include "elaborator/class_property_driver_names.h"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/type_spelled_by.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"

namespace delta {

ClassPropertyDriverNames::ClassPropertyDriverNames(
    ClassOfType class_of, const ClassPropertyTables& tables)
    : class_of_(std::move(class_of)), tables_(tables) {}

bool ClassPropertyDriverNames::NamesClassScope(const Expr& access) const {
  return access.is_scope_resolution &&
         class_of_(TypeSpelledBy(access.lhs)).has_value();
}

const Expr* ClassPropertyDriverNames::ClassScopedAccess(
    const Expr* target) const {
  const Expr* at = target;
  while (at->kind == ExprKind::kSelect ||
         (at->kind == ExprKind::kMemberAccess && !NamesClassScope(*at))) {
    at = at->kind == ExprKind::kSelect ? at->base : at->lhs;
  }
  return at->kind == ExprKind::kMemberAccess ? at : nullptr;
}

std::optional<std::string>
ClassPropertyDriverNames::DeclaringSpecializationName(const Expr& access) {
  const std::optional<ClassSpecialization> kWritten =
      class_of_(spelled_.emplace_back(TypeSpelledBy(access.lhs)));
  if (!kWritten) return std::nullopt;
  return OwnerOf(*kWritten, access.rhs->text);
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

std::string ClassPropertyDriverNames::DriverPrefix(const Expr* target) {
  std::string prefix = WrittenPrefix(target);
  const Expr* access = ClassScopedAccess(target);
  if (access == nullptr) return prefix;
  const std::size_t kWritten = WrittenPrefix(access->lhs).size();
  std::optional<std::string> name = DeclaringSpecializationName(*access);
  return name ? *name + prefix.substr(kWritten) : prefix;
}

}  // namespace delta
