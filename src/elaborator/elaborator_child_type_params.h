#pragma once

#include <functional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_param_restriction.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_type.h"

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct Expr;
struct ModuleDecl;
struct ModuleItem;

struct SavedTypedef {
  std::string_view name;
  bool existed = false;
  DataType prev;
};

using DefaultTypeReader = std::function<UnpackedArrayType(const DataType&)>;

using AssignedTypeReader = std::function<AssignedType(const Expr*, SourceLoc)>;

struct TypeParamAssignments {
  const ModuleItem* item;
  std::vector<std::pair<std::string_view, Expr*>> config;
  bool config_reset_all = false;
  std::vector<std::string_view> config_reset;
  AssignedTypeReader type_of;
  DefaultTypeReader default_type;
};

template <typename Overrides>
TypeParamAssignments TypeParamSourcesFor(const ModuleItem* item,
                                         const Overrides& overrides,
                                         const std::string& inst_path) {
  TypeParamAssignments from{item, {}, false, {}, {}, {}};
  for (const auto& ov : overrides) {
    if (ov.inst_path != inst_path) continue;
    if (ov.reset_all) from.config_reset_all = true;
    for (const auto& assignment : ov.params) {
      if (assignment.second != nullptr) {
        from.config.push_back(assignment);
      } else {
        from.config_reset.push_back(assignment.first);
      }
    }
  }
  return from;
}

struct OverridingType {
  std::string_view name;
  DataType type;
  SourceLoc loc;
};

struct AppliedTypeParams {
  std::vector<SavedTypedef> saved;
  AssignedTypes written;
  std::vector<OverridingType> overrides;
};

AppliedTypeParams ApplyChildTypeParams(const TypeParamAssignments& from,
                                       const ModuleDecl* child_decl,
                                       TypedefMap& typedefs, DiagEngine& diag);

void ReportChildTypeParamsOutsideRestrictions(
    const ModuleDecl* decl, const AppliedTypeParams& applied,
    const TypeParamRestrictionScope& scope, DiagEngine& diag);

DataType InInstantiatingScope(DataType dt, const TypedefMap& typedefs);

bool TypeParamPortHasDefault(const DataType& type);

std::vector<SavedTypedef> SaveTypedefs(
    const TypedefMap& typedefs,
    const std::unordered_set<std::string_view>& names);

void RestoreChildTypeParams(TypedefMap& typedefs,
                            const std::vector<SavedTypedef>& saved);

}  // namespace delta
