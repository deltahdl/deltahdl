#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/type_eval.h"
#include "simulator/sim_context_types.h"

namespace delta {

class Arena;
struct AssocArrayObject;
struct ClassDecl;
struct ClassObject;
struct ClassTypeInfo;
struct DataType;
struct Expr;
class SimContext;
struct Variable;

uint32_t SimParamTypeWidth(const DataType& type, const ScopeMap& scope,
                           const SimContext& ctx);

bool SimParamTypeIsSigned(const DataType& type, const SimContext& ctx);

class ClassParamSizer {
 public:
  explicit ClassParamSizer(const ClassDecl* decl) : decl_(decl) {}

  ClassParamSizer(const ClassDecl* decl, std::string_view type_scope)
      : decl_(decl), type_scope_(type_scope) {}

  const ClassDecl* Decl() const { return decl_; }

  Logic4Vec Value(size_t i, const Expr* expr, SimContext& ctx, Arena& arena);

  Logic4Vec Value(std::string_view name, const DataType* type, const Expr* expr,
                  SimContext& ctx, Arena& arena);

  void Record(size_t i, const Logic4Vec& val);

  void UseTypeActuals(const std::vector<DataType>* actuals) {
    type_actuals_ = actuals;
  }

  void BindTypeParam(size_t i, SimContext& ctx) const;

  EnumTypeVisitor BindingLabels(SimContext& ctx);

 private:
  void BindLabels(const DataType& enumeration, SimContext& ctx);

  const DataType* TypeParamType(size_t i) const;

  DataType BoundType(const DataType& type, std::string_view name) const;

  std::optional<DataType> Bound(const DataType& type, size_t param_limit,
                                size_t member_limit) const;

  std::optional<DataType> TypeParamBound(size_t i) const;

  std::optional<DataType> ElementBound(std::string_view name,
                                       size_t param_limit,
                                       size_t member_limit) const;

  Logic4Vec TypedValue(std::string_view name, const DataType& type,
                       const Expr* expr, SimContext& ctx, Arena& arena);

  const ClassDecl* decl_;
  std::string_view type_scope_;
  ScopeMap scope_;
  const std::vector<DataType>* type_actuals_ = nullptr;
};

void MarkUnboundedClassParams(ClassObject* obj, const ClassDecl* decl);

void CreateClassParamLocal(const ClassDecl& decl, size_t i,
                           const Logic4Vec& value, SimContext& ctx);

void BindClassParams(const ClassTypeInfo& cls, SimContext& ctx);

uint32_t OuterParamPartsWidth(const DataType& type, const ClassDecl& decl,
                              SimContext& ctx);

using ParamValueLookup = std::function<const Logic4Vec&(std::string_view)>;
using ParamValueStore = std::function<void(std::string_view, const Logic4Vec&)>;

struct ClassParamStorage {
  ParamValueLookup header;
  ParamValueStore store;
  ClassTypeInfo* sized = nullptr;
  const ClassTypeInfo* declared_by = nullptr;
};

void EnterClassDeclaration(const ClassTypeInfo& cls, SimContext& ctx);

class ActualReaderScope {
 public:
  ActualReaderScope(const ClassTypeInfo& cls, std::string_view property,
                    SimContext& ctx);
  ~ActualReaderScope();
  ActualReaderScope(const ActualReaderScope&) = delete;
  ActualReaderScope& operator=(const ActualReaderScope&) = delete;

 private:
  const ClassTypeInfo* left_;
  SimContext& ctx_;
};

std::vector<DataType> TypesOfTheReader(const std::vector<DataType>& written,
                                       SimContext& ctx);

struct HeldParamArray {
  std::string_view name;
  ArrayInfo shape;
  std::vector<Variable*> elements;
  const AssocArrayObject* entries = nullptr;
};

struct EarlierHeaderArray {
  size_t index = 0;
  std::optional<HeldParamArray> written;
};

Expr* OverrideExprOf(const std::vector<DataType>& actuals, size_t i,
                     std::string_view name);

std::vector<EarlierHeaderArray> HeaderArraysReadByDefault(
    const ClassTypeInfo& cls, size_t i, const std::vector<DataType>& actuals,
    SimContext& ctx, Arena& arena);

void BindHeaderArrays(const ClassTypeInfo& cls,
                      const std::vector<EarlierHeaderArray>& arrays,
                      SimContext& ctx, Arena& arena);

void BindDefaultHeaderArray(const ClassTypeInfo& cls, size_t i, SimContext& ctx,
                            Arena& arena);

void FoldClassBodyParams(ClassParamSizer sizer,
                         const ClassParamStorage& storage, SimContext& ctx,
                         Arena& arena);

ClassParamStorage ClassStaticStorage(ClassTypeInfo* info);

TypedefMap TypeParamTypes(const ClassDecl* decl,
                          const std::vector<DataType>& actuals,
                          const SimContext& ctx);

DataType ClassPropertyType(const DataType& type, const ClassDecl* cls,
                           const TypedefMap& type_params);
TypedefMap ClassNamedTypes(const ClassDecl* decl, TypedefMap types,
                           const SimContext& ctx);

TypedefMap EnclosingClassTypes(const ClassTypeInfo* info,
                               const SimContext& ctx);
bool NamesNestedClass(const DataType& type, const ClassTypeInfo& info);

uint32_t ClassScopedTypeWidth(const DataType& type, const TypedefMap& types,
                              const ScopeMap& scope);
bool ClassPropertyIs4State(const DataType& type, const TypedefMap& types,
                           const SimContext& ctx);
bool ClassPropertyIsSigned(const DataType& type, const TypedefMap& types,
                           const SimContext& ctx);

}  // namespace delta
