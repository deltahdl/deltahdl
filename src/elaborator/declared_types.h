#pragma once

#include <functional>
#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/aggregate_shape.h"

namespace delta {

struct ClassDecl;
struct DataType;
struct Expr;
struct ModuleDecl;
struct ModuleItem;

struct LocalScope {
  std::vector<const ModuleItem*> typedefs;
  std::vector<std::string_view> constants;
  const LocalScope* outer = nullptr;
};

struct DeclaredType {
  const DataType& type;
  const std::vector<Expr*>& unpacked_dims;
  SourceLoc loc;
  const ModuleItem* nettype = nullptr;
  const LocalScope* locals = nullptr;
};

using DeclaredTypeVisit = std::function<void(const DeclaredType&)>;

void ForEachInnerDeclaredType(const ModuleDecl* decl,
                              const DeclaredTypeVisit& visit);

void ForEachItemDeclaredType(const ModuleItem* item,
                             const DeclaredTypeVisit& visit);

void ForEachClassDeclaredType(const ClassDecl* cls,
                              const DeclaredTypeVisit& visit);

void ForEachUnitItemDeclaredType(const ModuleItem* item,
                                 const DeclaredTypeVisit& visit);

void CheckDeclaredTypeRules(
    const DeclaredType& declared, const AggregateShapeCtx& ctx,
    const std::function<bool(std::string_view)>& names_covergroup = {});

}  // namespace delta
