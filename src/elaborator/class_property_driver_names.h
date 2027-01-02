#pragma once

#include <deque>
#include <functional>
#include <optional>
#include <string>
#include <string_view>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/specialization_names.h"
#include "elaborator/type_eval.h"
#include "parser/ast_type.h"

namespace delta {

class Arena;
struct CompilationUnit;
struct Expr;

using ClassOfType =
    std::function<std::optional<ClassSpecialization>(const DataType&)>;

struct ClassPropertyTables {
  const CompilationUnit* unit;
  const ScopeMap& scope;
  const TypedefMap& typedefs;
  Arena& arena;
  SpecializationNames& names;
};

class ClassPropertyDriverNames {
 public:
  ClassPropertyDriverNames(ClassOfType class_of,
                           const ClassPropertyTables& tables);

  std::string WrittenPrefix(const Expr* target) const;
  std::string DriverPrefix(const Expr* target);
  std::optional<std::string> OwnerOf(ClassSpecialization owner,
                                     std::string_view property);

 private:
  bool NamesClassScope(const Expr& access) const;
  const Expr* ClassScopedAccess(const Expr* target) const;
  std::optional<std::string> DeclaringSpecializationName(const Expr& access);

  ClassOfType class_of_;
  ClassPropertyTables tables_;
  std::deque<DataType> spelled_;
};

}  // namespace delta
