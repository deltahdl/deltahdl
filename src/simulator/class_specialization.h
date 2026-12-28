#pragma once

#include <cstdint>
#include <functional>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "elaborator/const_eval.h"
#include "simulator/class_object.h"

namespace delta {

class Arena;
class SimContext;
struct ClassDecl;
struct DataType;
struct Expr;

struct PropertyArrayDim {
  uint32_t size = 0;
  int64_t lo = 0;
  bool descending = false;
};

PropertyArrayDim FoldPropertyDimension(const Expr* dim, const ScopeMap& scope,
                                       SimContext& ctx, Arena& arena);

ClassTypeInfo* SpecializationOf(ClassTypeInfo* generic,
                                const std::vector<DataType>& actuals,
                                SimContext& ctx, Arena& arena);

using BoundReader = std::function<Expr*(Expr*)>;

ClassTypeInfo* SpecializationReading(ClassTypeInfo* generic,
                                     const std::vector<DataType>& actuals,
                                     const BoundReader& read, SimContext& ctx,
                                     Arena& arena);

Expr* WrittenBound(Expr* bound, SimContext& ctx, Arena& arena);

std::vector<DataType> WithWrittenBoundsFolded(
    const std::vector<DataType>& actuals, SimContext& ctx, Arena& arena);

ClassTypeInfo* OperandTypedSpecializationOf(ClassTypeInfo* generic,
                                            std::vector<DataType> actuals,
                                            SimContext& ctx);

void BuildVTable(ClassTypeInfo* info);

void BindDeclarationBase(ClassTypeInfo* info, SimContext& ctx, Arena& arena);

bool IsBareTypeName(const DataType& type);

std::vector<DataType> ActualsUnderSpecialization(
    const ClassTypeInfo* holder, const std::vector<DataType>& written,
    SimContext& ctx);

ClassTypeInfo* SpecializationUnderOwnParams(
    const ClassTypeInfo* info, ClassTypeInfo* generic,
    const std::vector<DataType>& written, SimContext& ctx, Arena& arena);

ClassTypeInfo* ClassNamedByTypeParam(std::string_view name, SimContext& ctx,
                                     Arena& arena);

void InitSpecializationStaticProperties(ClassTypeInfo* spec, SimContext& ctx,
                                        Arena& arena);

void LowerNestedClassesUnder(ClassTypeInfo* outer, SimContext& ctx,
                             Arena& arena);

const DataType* EnclosingTypeActual(const ClassTypeInfo* cls,
                                    std::string_view name);

const DataType* TypeParamOfSpecialization(const ClassTypeInfo& spec,
                                          std::string_view name);

const DataType* RunningClassTypedefType(std::string_view name, SimContext& ctx);

const DataType* RunningClassScalarType(const DataType& type, SimContext& ctx);

ClassTypeInfo* NestedClassAlongScopes(const DataType& type, SimContext& ctx,
                                      Arena& arena,
                                      std::string_view package = {});

ClassTypeInfo* ClassAlongScopes(const DataType& type, SimContext& ctx,
                                Arena& arena, std::string_view package = {});

const std::vector<DataType>& OwnClassActuals(const DataType& type);

ClassTypeInfo* ScopeNamedSpecialization(const Expr* base, SimContext& ctx,
                                        Arena& arena);

bool TryScopeSpecializationStaticMember(const Expr* expr, SimContext& ctx,
                                        Arena& arena, Logic4Vec& out);

const DataType* RunningTypeActual(std::string_view name, SimContext& ctx);

std::string_view PropertyTypeParam(const ClassDecl* decl,
                                   std::string_view property);

bool SizeFromTypeParamType(ClassTypeInfo::PropertyInfo& prop,
                           const DataType& type, const ScopeMap& scope,
                           SimContext& ctx);

bool TypeParamPropertyAs(ClassTypeInfo::PropertyInfo& prop,
                         const ClassDecl* decl, const DataType& type,
                         const ScopeMap& scope, SimContext& ctx);

void SizeDefaultTypeParamProperties(ClassTypeInfo* info,
                                    const std::vector<DataType>& actuals,
                                    const ScopeMap& scope, SimContext& ctx);

}  // namespace delta
