#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

class Arena;
struct ClassDecl;
struct CompilationUnit;
struct ModuleItem;
struct ParamTypeShape;

struct SpecializedClassType {
  DataType type;
  std::vector<Expr*> unpacked_dims;
  bool names_argument = false;
};

std::optional<SpecializedClassType> SpecializeClassScopedType(
    const DataType& dtype, const CompilationUnit* unit,
    const ScopeMap& module_scope, const TypedefMap& typedefs, Arena& arena);

bool SpecializeClassScopedTypedef(ModuleItem* item, const CompilationUnit* unit,
                                  const ScopeMap& module_scope,
                                  const TypedefMap& typedefs, Arena& arena);

void SpecializeClassScopedTypeDeclaration(ModuleItem* item,
                                          const CompilationUnit* unit,
                                          const ScopeMap& module_scope,
                                          const TypedefMap& typedefs,
                                          Arena& arena);

void ResolveClassScopedFormalTypes(ModuleItem& item,
                                   const CompilationUnit* unit,
                                   const ScopeMap& module_scope,
                                   const TypedefMap& typedefs, Arena& arena);

bool FoldPackedDims(DataType& type, const ScopeMap& scope, Arena& arena);

struct ClassSpecialization {
  const ClassDecl* cls = nullptr;
  const std::vector<DataType>* args = nullptr;
};

struct BoundArguments {
  std::vector<DataType> types;
  std::vector<int64_t> values;
};

std::optional<BoundArguments> ArgumentsOf(
    const ClassSpecialization& specialization, const ScopeMap& module_scope,
    const TypedefMap& typedefs);

bool SameArguments(const BoundArguments& a, const BoundArguments& b);

std::optional<bool> SameSpecialization(const ClassSpecialization& a,
                                       const ClassSpecialization& b,
                                       const ScopeMap& module_scope,
                                       const TypedefMap& typedefs);

const DataType* ArgumentFor(const std::vector<DataType>& args,
                            std::size_t index, std::string_view name);

bool GivesArgument(const DataType* arg);

DataType TypeParamActual(const ClassDecl* cls, std::size_t index,
                         const DataType* arg);

struct ValueWritten {
  const Expr* value;
  const ScopeMap& constants;
};

std::optional<int64_t> WholeNumberIn(const ParameterValue& value);

std::optional<ParameterValue> ValueHeldBy(const DataType& type,
                                          const ScopeMap& around_type,
                                          const ValueWritten& written);

std::optional<ParameterValue> ValueHeldIn(const ParamTypeShape& shape,
                                          const ValueWritten& written);

struct NameOfValue {
  Expr scope;
  Expr name;
  Expr access;
};

const Expr* ValueGivenBy(const DataType& arg, NameOfValue& written);

std::optional<SpecializedClassType> SpecializedMemberType(
    const ClassSpecialization& handle, const SpecializedClassType& written,
    const ScopeMap& module_scope, const TypedefMap& typedefs, Arena& arena);

const std::vector<DataType>* SpecializedExtendsArguments(
    const ClassSpecialization& handle, const ScopeMap& module_scope,
    const TypedefMap& typedefs, Arena& arena);

}  // namespace delta
