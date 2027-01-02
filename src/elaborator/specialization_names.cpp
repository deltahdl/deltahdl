#include "elaborator/specialization_names.h"

#include <algorithm>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"

namespace delta {

const std::string& SpecializationNames::NameOf(
    const ClassSpecialization& specialization, const ScopeMap& scope,
    const TypedefMap& typedefs) {
  std::optional<BoundArguments> arguments =
      ArgumentsOf(specialization, scope, typedefs);
  const auto kSeen = std::ranges::find_if(named_, [&](const Named& seen) {
    return seen.cls == specialization.cls && seen.arguments && arguments &&
           SameArguments(*seen.arguments, *arguments);
  });
  if (kSeen != named_.end()) return kSeen->name;
  return named_
      .emplace_back(
          Named{std::format("{}#{}", specialization.cls->name, named_.size()),
                specialization.cls, std::move(arguments)})
      .name;
}

const ClassDecl& SpecializationNames::ClassNamed(std::string_view name) const {
  return *std::ranges::find(named_, name, &Named::name)->cls;
}

}  // namespace delta
