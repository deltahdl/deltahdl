#include "elaborator/declared_classes.h"

#include <algorithm>
#include <cstddef>
#include <vector>

#include "elaborator/class_member_names.h"
#include "elaborator/class_specialization_walk.h"
#include "elaborator/std_package.h"
#include "elaborator/type_site_lookup.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_type.h"

namespace delta {

bool IsSetOnceElaborated(const ScopedValue& type) {
  const bool kIsGivenArguments = type.given != nullptr && !type.given->empty();
  return type.overridable || type.operand != nullptr || kIsGivenArguments;
}

const ClassScopeWalk& DeclaredClasses::UnitOf(const ClassDecl& cls) const {
  const CompilationUnit& unit = UnitDeclaring(cls, among_);
  const auto [kAt, kFresh] = units_.try_emplace(&unit, unit);
  if (kFresh) kAt->second.WalkUnit(unit);
  return kAt->second;
}

ScopedValue DeclaredClasses::TypeIn(const ClassDecl& cls,
                                    const DataType& type) const {
  const ClassScopeWalk& unit = UnitOf(cls);
  const NameScope& members = unit.MembersOf(cls);
  return type.written_type_ref == nullptr
             ? unit.Scopes().TypeOf(type, members)
             : unit.Scopes().TypeReferredTo(*type.written_type_ref, members);
}

static bool IsOneClass(const ScopedValue& a, const ScopedValue& b) {
  return a.cls == b.cls && (a.cls != nullptr || a.std_class == b.std_class);
}

bool DeclaredClasses::MayDeriveFrom(const ClassDecl& cls,
                                    const ScopedValue& base) const {
  std::vector<const ClassDecl*> reached{&cls};
  for (std::size_t i = 0; i < reached.size(); ++i) {
    const ClassDecl& at = *reached[i];
    const ClassScopeWalk& unit = UnitOf(at);
    const NameScope kHeader = HeaderScopeOf(at, unit.MembersOf(at));
    for (const auto& [kScope, kName] : NamedBasesOf(at)) {
      const ScopedValue kParent =
          unit.Scopes().TypeOf(TypeNamed(kScope, kName), kHeader);
      const bool kIsKnown =
          kParent.cls != nullptr ||
          StdPackageMemberNamed(kParent.std_class).has_value();
      if (!kIsKnown || kParent.overridable || IsOneClass(kParent, base))
        return true;
      if (kParent.cls != nullptr &&
          !std::ranges::contains(reached, kParent.cls))
        reached.push_back(kParent.cls);
    }
  }
  return false;
}

}  // namespace delta
