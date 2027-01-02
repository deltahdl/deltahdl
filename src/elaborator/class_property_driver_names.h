#pragma once

#include <deque>
#include <functional>
#include <optional>
#include <string>
#include <string_view>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/outer_part.h"
#include "elaborator/specialization_names.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_type.h"

namespace delta {

class Arena;
struct CompilationUnit;
struct Expr;

using ClassOfType =
    std::function<std::optional<ClassSpecialization>(const DataType&)>;

using TypeOfProperty = std::function<std::optional<UnpackedArrayType>(
    const ClassSpecialization& handle, std::string_view property)>;

struct ClassPropertyTables {
  const CompilationUnit* unit;
  const ScopeMap& scope;
  const TypedefMap& typedefs;
  Arena& arena;
  SpecializationNames& names;
  const ExprTypeScope& types;
};

class ClassPropertyDriverNames {
 public:
  ClassPropertyDriverNames(ClassOfType class_of, TypeOfProperty property_type,
                           const ClassPropertyTables& tables);

  std::string WrittenPrefix(const Expr* target) const;
  std::string PartPrefix(const Expr* target) const;
  std::string DriverPrefix(const Expr* target);
  OuterPart PartOfOuterVariable(const Expr* target) const;
  std::optional<std::string> StaticPart(const ClassSpecialization& handle,
                                        std::string_view element);

 private:
  struct ScopedProperty {
    const Expr* access;
    ClassSpecialization handle;
  };

  std::optional<ScopedProperty> ClassScopedProperty(const Expr* target);
  bool IsObject(const Expr& prefix) const;
  const Expr* ObjectIn(const Expr* target) const;
  std::optional<std::string> OwnerOf(ClassSpecialization owner,
                                     std::string_view property);
  std::string PartOfObject(std::string_view steps,
                           const UnpackedArrayType& object) const;

  ClassOfType class_of_;
  TypeOfProperty property_type_;
  ClassPropertyTables tables_;
  std::deque<DataType> spelled_;
};

}  // namespace delta
