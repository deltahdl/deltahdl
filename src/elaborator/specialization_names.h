#pragma once

#include <deque>
#include <optional>
#include <string>
#include <string_view>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"

namespace delta {

class SpecializationNames {
 public:
  const std::string& NameOf(const ClassSpecialization& specialization,
                            const ScopeMap& scope, const TypedefMap& typedefs);

  const ClassDecl& ClassNamed(std::string_view name) const;

 private:
  struct Named {
    std::string name;
    const ClassDecl* cls;
    std::optional<BoundArguments> arguments;
  };

  std::deque<Named> named_;
};

}  // namespace delta
