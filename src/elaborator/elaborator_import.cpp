#include <algorithm>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_child_type_params.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/nettype_registration.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/sensitivity.h"
#include "elaborator/type_eval.h"
#include "elaborator/unit_scope_order.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {
namespace {

using TypedefDims = std::unordered_map<std::string_view, std::vector<Expr*>>;

struct ImportScope {
  TypedefMap& typedefs;
  TypedefDims& td_array_dims;
  std::unordered_set<std::string_view>& aggregate_typedefs;
  ScopeMap& cu_param_scope;
  std::unordered_set<std::string_view>& class_names;
  std::unordered_set<std::string_view>& covergroup_names;
  std::unordered_set<std::string_view>& parameterized_classes;
  std::unordered_map<std::string_view, const ModuleItem*>& func_decls;
  NettypeTables nettypes;
  Arena& arena;
};

void RegisterImportedNettype(std::string_view pkg, std::string_view nettype,
                             std::string_view name, const ImportScope& scope) {
  CopyNettype(std::string(pkg) + "::" + std::string(nettype), name,
              scope.typedefs, scope.nettypes);
}

bool BindRecordedConstant(std::string_view package, std::string_view constant,
                          std::string_view name, const ImportScope& scope) {
  const std::string kQualified = std::format("{}.{}", package, constant);
  auto it = scope.cu_param_scope.find(kQualified);
  if (it == scope.cu_param_scope.end()) return false;
  const int64_t kValue = it->second;
  scope.cu_param_scope[name] = kValue;
  SetTwoStateReading(scope.cu_param_scope, name,
                     RecordedTwoStateReading(scope.cu_param_scope, kQualified));
  return true;
}

void RegisterExportedConstants(const PackageDecl& pkg, const ImportItem& item,
                               const ImportScope& scope) {
  for (std::string& exported :
       ConstantNamesExportedBy(pkg, scope.cu_param_scope)) {
    if (!item.is_wildcard && exported != item.item_name) continue;
    const std::string_view kName =
        *scope.arena.Create<std::string>(std::move(exported));
    BindRecordedConstant(pkg.name, kName, kName, scope);
  }
}

void RegisterImportedParam(const ModuleItem* pi, const PackageDecl& pkg,
                           std::string_view name, const ImportScope& scope) {
  if (BindRecordedConstant(pkg.name, pi->name, name, scope)) return;
  const DataType kType = InPackageScope(pi->data_type, pkg);
  auto val = FoldDeclaredParamValue(pi->init_expr, kType, scope.cu_param_scope);
  if (!val) return;
  scope.cu_param_scope[name] = *val;
  SetTwoStateReading(
      scope.cu_param_scope, name,
      TwoStateReading(pi->init_expr, kType, scope.cu_param_scope, *val));
}

void RegisterImportItem(const ModuleItem* pi, const PackageDecl& pkg,
                        std::string_view name, ImportScope scope) {
  if (pi->kind == ModuleItemKind::kClassDecl) {
    scope.class_names.insert(name);
    if (!pi->class_decl->params.empty()) {
      scope.parameterized_classes.insert(name);
    }
  } else if (pi->kind == ModuleItemKind::kFunctionDecl &&
             pi->method_class.empty()) {
    scope.func_decls[name] = pi;
  } else if (pi->kind == ModuleItemKind::kCovergroupDecl) {
    scope.covergroup_names.insert(name);
  } else if (pi->kind == ModuleItemKind::kNettypeDecl) {
    RegisterImportedNettype(pkg.name, pi->name, name, scope);
  } else if (pi->kind == ModuleItemKind::kTypedef) {
    DataType type = PackageTypedefType(*pi, pkg, scope.arena);
    SizeNestedClassHandleMembers(type, scope.typedefs,
                                 {scope.class_names, scope.covergroup_names},
                                 scope.arena, pkg.name);
    FoldTypeDims(type, PackageConstants(scope.cu_param_scope, pkg),
                 scope.arena);
    scope.typedefs[name] = std::move(type);
    scope.td_array_dims.erase(name);
    if (!pi->unpacked_dims.empty()) {
      scope.aggregate_typedefs.insert(name);
      scope.td_array_dims[name] = scope.td_array_dims.at(
          std::string(pkg.name) + "::" + std::string(pi->name));
    }
  } else if (pi->kind == ModuleItemKind::kParamDecl) {
    RegisterImportedParam(pi, pkg, name, scope);
  }
}

const PackageDecl* FindPackageByName(const CompilationUnit* unit,
                                     std::string_view pkg_name) {
  for (const auto* p : unit->packages) {
    if (p->name == pkg_name) return p;
  }
  return nullptr;
}

void RegisterWildcardImport(const PackageDecl* pkg, ImportScope scope) {
  for (const auto* pi : pkg->items) {
    if (!pi->name.empty()) RegisterImportItem(pi, *pkg, pi->name, scope);
  }
}

void RegisterNamedImport(const PackageDecl* pkg, std::string_view target,
                         ImportScope scope) {
  for (const auto* pi : pkg->items) {
    if (pi->name == target) {
      RegisterImportItem(pi, *pkg, target, scope);
      return;
    }
  }
  BindRecordedConstant(pkg->name, target, target, scope);
}

bool IsTypeDeclaration(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kTypedef ||
         (item.kind == ModuleItemKind::kParamDecl &&
          item.data_type.kind == DataTypeKind::kVoid);
}

std::unordered_set<std::string_view> TypesDeclaredAmong(
    const std::vector<ModuleItem*>& items,
    std::unordered_set<std::string_view> names) {
  for (const ModuleItem* item : items) {
    if (IsTypeDeclaration(*item)) names.insert(item->name);
  }
  return names;
}

void ApplyImport(const ImportItem& import_item, const CompilationUnit* unit,
                 ImportScope scope) {
  const PackageDecl* pkg = FindPackageByName(unit, import_item.package_name);
  if (!pkg) return;
  if (import_item.is_wildcard) {
    RegisterWildcardImport(pkg, scope);
  } else {
    RegisterNamedImport(pkg, import_item.item_name, scope);
  }
  RegisterExportedConstants(*pkg, import_item, scope);
}

struct SavedDims {
  std::string_view name;
  std::optional<std::vector<Expr*>> dims;
};

std::vector<SavedDims> SaveDims(
    const TypedefDims& all, const std::unordered_set<std::string_view>& names) {
  std::vector<SavedDims> saved;
  for (std::string_view name : names) {
    auto it = all.find(name);
    saved.push_back(
        {.name = name,
         .dims = it == all.end()
                     ? std::nullopt
                     : std::optional<std::vector<Expr*>>(it->second)});
  }
  return saved;
}

void RestoreDims(TypedefDims& all, const std::vector<SavedDims>& saved) {
  for (const SavedDims& entry : saved) {
    if (entry.dims) {
      all.insert_or_assign(entry.name, *entry.dims);
    } else {
      all.erase(entry.name);
    }
  }
}

}  // namespace

void Elaborator::ApplyImportHere(const ImportItem& import_item) {
  ApplyImport(import_item, unit_,
              {.typedefs = typedefs_,
               .td_array_dims = td_array_dims_,
               .aggregate_typedefs = aggregate_typedef_names_,
               .cu_param_scope = cu_param_scope_,
               .class_names = class_names_,
               .covergroup_names = covergroup_names_,
               .parameterized_classes = parameterized_class_names_,
               .func_decls = func_decls_,
               .nettypes = {.names = nettype_names_,
                            .resolve_funcs = nettype_resolve_funcs_,
                            .canonical = nettype_canonical_},
               .arena = arena_});
}

void Elaborator::ApplyCompilationUnitImports(const ModuleDecl* decl,
                                             RtlirModule* mod) {
  for (const auto* item : UnitItemsBefore(unit_, decl->range.start)) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& imp = item->import_item;
    ApplyImportHere(imp);
    mod->imports.push_back(RtlirImport{imp.package_name, imp.item_name,
                                       imp.is_wildcard, std::string_view(),
                                       true});
  }
}

void Elaborator::ApplyHeaderImports(const ModuleDecl* decl, RtlirModule* mod) {
  for (const auto* item : decl->items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& imp = item->import_item;
    if (!imp.is_header) continue;
    ApplyImportHere(imp);
    mod->imports.push_back(RtlirImport{imp.package_name, imp.item_name,
                                       imp.is_wildcard, std::string_view(),
                                       false});
  }
}

void Elaborator::ApplyEntryImports(const ModuleDecl* decl, RtlirModule* mod) {
  const std::vector<SavedTypedef> kTypeParams =
      SaveTypedefs(typedefs_, decl->type_param_names);
  const std::vector<SavedDims> kTypeParamDims =
      SaveDims(td_array_dims_, decl->type_param_names);
  ApplyCompilationUnitImports(decl, mod);
  ApplyHeaderImports(decl, mod);
  RestoreChildTypeParams(typedefs_, kTypeParams);
  RestoreDims(td_array_dims_, kTypeParamDims);
}

static bool DeclaresTypeNamed(const CompilationUnit* unit,
                              std::string_view package, std::string_view name) {
  const auto kNamesTheType = [name](const ModuleItem* item) {
    return (item->name == name || DeclaredNameOf(item->name) == name) &&
           (IsTypeDeclaration(*item) ||
            item->kind == ModuleItemKind::kClassDecl ||
            item->kind == ModuleItemKind::kNettypeDecl);
  };
  return std::ranges::any_of(unit->packages, [&](const PackageDecl* candidate) {
    return candidate->name == package &&
           std::ranges::any_of(candidate->items, kNamesTheType);
  });
}

void Elaborator::RecordBlockImport(const ImportItem& import_item,
                                   std::string_view step, RtlirModule* mod) {
  for (const auto& [kName, kPackage] :
       NamesProvidedBy(unit_, pkg_provided_names_, import_item.package_name)) {
    if (!import_item.is_wildcard && kName != import_item.item_name) continue;
    if (DeclaresTypeNamed(unit_, kPackage, kName)) {
      mod->block_types.push_back({.gen_block_prefix = step, .name = kName});
      continue;
    }
    RtlirImportedName imported{.gen_block_prefix = step,
                               .name = kName,
                               .package = kPackage,
                               .value = std::nullopt,
                               .two_state_reading = std::nullopt};
    const std::string kKey = std::format("{}.{}", kPackage, kName);
    auto constant = cu_param_scope_.find(kKey);
    if (constant != cu_param_scope_.end()) {
      imported.value = constant->second;
      imported.two_state_reading =
          RecordedTwoStateReading(cu_param_scope_, kKey);
    }
    mod->block_imported_names.push_back(imported);
  }
}

void Elaborator::ApplyBodyImport(const ImportItem& import_item) {
  if (import_item.is_header) return;
  const std::vector<SavedTypedef> kDeclared =
      SaveTypedefs(typedefs_, TypesDeclaredHere());
  const std::vector<SavedDims> kDeclaredDims =
      SaveDims(td_array_dims_, TypesDeclaredHere());
  ApplyImportHere(import_item);
  RestoreChildTypeParams(typedefs_, kDeclared);
  RestoreDims(td_array_dims_, kDeclaredDims);
  if (gen_body_owners_.empty())
    inference_funcs_.funcs.insert(func_decls_.begin(), func_decls_.end());
}

std::unordered_set<std::string_view> Elaborator::TypesDeclaredHere() const {
  if (gen_body_owners_.empty()) {
    const ModuleDecl& decl = *module_decl_path_.back();
    return TypesDeclaredAmong(decl.items, decl.type_param_names);
  }
  return TypesDeclaredAmong(
      *static_cast<const std::vector<ModuleItem*>*>(gen_body_owners_.back()),
      {});
}

}  // namespace delta
