#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/dollar_contexts.h"
#include "elaborator/dollar_parameter_values.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_data.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/nettype_registration.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/std_package.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_ref_walks.h"
#include "elaborator/unit_param_values.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/ast_type.h"

namespace delta {

size_t LibrarySearchPosition(std::string_view library,
                             const std::vector<std::string>& order) {
  for (size_t i = 0; i < order.size(); ++i) {
    if (order[i] == library) return i;
  }
  return order.size();
}

bool SelectedLibraryListInForce(const std::vector<std::string>& order,
                                bool strict) {
  return strict && !order.empty();
}

bool LibraryExcludedBySelectedList(std::string_view library,
                                   const std::vector<std::string>& order,
                                   bool strict) {
  if (!SelectedLibraryListInForce(order, strict)) return false;
  return LibrarySearchPosition(library, order) == order.size();
}

namespace {

ModuleDecl* FindCellInLibrary(std::string_view target_lib,
                              std::string_view use_cell,
                              CompilationUnit* unit) {
  const std::vector<ModuleDecl*>* const kCellKinds[] = {
      &unit->modules, &unit->interfaces, &unit->programs, &unit->checkers};
  for (const auto* decls : kCellKinds) {
    for (auto* decl : *decls) {
      if (decl->is_extern) continue;
      if (decl->library == target_lib && decl->name == use_cell) return decl;
    }
  }
  return nullptr;
}

std::optional<ModuleDecl*> FindInstanceUseOverride(
    const std::string& current_inst_path,
    const std::vector<std::tuple<std::string, std::string, std::string>>&
        instance_use_overrides,
    CompilationUnit* unit) {
  if (current_inst_path.empty()) return std::nullopt;
  for (const auto& [kPath, kUlib, kUcell] : instance_use_overrides) {
    if (kPath != current_inst_path) continue;
    return FindCellInLibrary(kUlib, kUcell, unit);
  }
  return std::nullopt;
}

template <typename Decls>
static void AppendNamedDecls(const Decls& decls, std::string_view name,
                             std::vector<ModuleDecl*>& candidates) {
  for (auto* d : decls) {
    if (d->name == name && !d->is_extern) candidates.push_back(d);
  }
}

void CollectModuleCandidates(std::string_view name, CompilationUnit* unit,
                             std::vector<ModuleDecl*>& candidates,
                             ModuleDecl*& extern_decl) {
  for (auto* mod : unit->modules) {
    if (mod->name != name) continue;
    if (mod->is_extern) {
      if (!extern_decl) extern_decl = mod;
    } else {
      candidates.push_back(mod);
    }
  }
  AppendNamedDecls(unit->interfaces, name, candidates);
  AppendNamedDecls(unit->programs, name, candidates);
  AppendNamedDecls(unit->checkers, name, candidates);
}

std::vector<ModuleDecl*> FilterCandidatesByLibrary(
    const std::vector<ModuleDecl*>& candidates,
    const std::vector<std::string>& liblist) {
  std::vector<ModuleDecl*> filtered;
  filtered.reserve(candidates.size());
  for (auto* c : candidates) {
    for (const auto& lib : liblist) {
      if (lib == c->library) {
        filtered.push_back(c);
        break;
      }
    }
  }
  return filtered;
}

ModuleDecl* PickByLibraryOrder(const std::vector<ModuleDecl*>& candidates,
                               const std::vector<std::string>& order) {
  ModuleDecl* best = candidates.front();
  size_t best_pri = LibrarySearchPosition(best->library, order);
  for (size_t i = 1; i < candidates.size(); ++i) {
    size_t pri = LibrarySearchPosition(candidates[i]->library, order);
    if (pri < best_pri) {
      best = candidates[i];
      best_pri = pri;
    }
  }
  return best;
}

ModuleDecl* FindNonModuleDesign(std::string_view name, CompilationUnit* unit) {
  auto pit = std::find_if(
      unit->programs.begin(), unit->programs.end(),
      [name](auto* p) { return p->name == name && !p->is_extern; });
  if (pit != unit->programs.end()) return *pit;

  auto iit = std::find_if(
      unit->interfaces.begin(), unit->interfaces.end(),
      [name](auto* i) { return i->name == name && !i->is_extern; });
  if (iit != unit->interfaces.end()) return *iit;

  auto cit = std::find_if(unit->checkers.begin(), unit->checkers.end(),
                          [name](auto* c) { return c->name == name; });
  if (cit != unit->checkers.end()) return *cit;

  return nullptr;
}

void RecordPackageConstant(std::string_view pkg_name, std::string_view name,
                           int64_t value, ScopeMap& cu_param_scope,
                           Arena& arena) {
  auto* qname = arena.Create<std::string>(std::string(pkg_name) + "." +
                                          std::string(name));
  cu_param_scope[*qname] = value;
}

struct PackageRegistration {
  const PackageDecl& pkg;
  ScopeMap values;
  ScopeMap& cu_param_scope;
  Arena& arena;
};

void RegisterOnePackageParam(ModuleItem* item, PackageRegistration& reg) {
  if (item->kind != ModuleItemKind::kParamDecl) return;
  const DataType kType = InPackageScope(item->data_type, reg.pkg);
  RegisterUnitParamValue({reg.pkg.name, item->name, item->init_expr, kType,
                          item->unpacked_dims, reg.values});
  auto val = FoldDeclaredParamValue(item->init_expr, kType, reg.values);
  if (!val) return;
  RecordPackageConstant(reg.pkg.name, item->name, *val, reg.cu_param_scope,
                        reg.arena);
  reg.values[item->name] = *val;
  auto reading = TwoStateReading(item->init_expr, kType, reg.values, *val);
  SetTwoStateReading(reg.values, item->name, reading);
  SetTwoStateReading(reg.cu_param_scope,
                     std::string(reg.pkg.name) + "." + std::string(item->name),
                     reading);
}

void RegisterPackageEnumConstants(ModuleItem* item, std::size_t at,
                                  const CompilationUnit& unit,
                                  PackageRegistration& reg) {
  for (const RtlirEnumMember& m :
       BindEnumConstantsOfItem(item, reg.values, reg.arena)) {
    RecordPackageConstant(reg.pkg.name, m.name, m.value, reg.cu_param_scope,
                          reg.arena);
    const DataType kBase =
        InPackageScopeAt(EnumBaseType(*m.enumeration), reg.pkg, at, unit);
    RegisterUnitEnumConstant(
        {.scope = reg.pkg.name,
         .name = m.name,
         .written = m.written,
         .holds_four_states = Is4stateType(kBase, RegisteredTypedefsOrNone()),
         .module = nullptr,
         .module_scopes = nullptr});
  }
}

void RegisterPackageParams(CompilationUnit* unit, ScopeMap& cu_param_scope,
                           Arena& arena) {
  for (auto* pkg : unit->packages) {
    UnitNamePrefixGuard prefix_guard(pkg->name);
    PackageRegistration reg{*pkg, cu_param_scope, cu_param_scope, arena};
    for (std::size_t i = 0; i < pkg->items.size(); ++i) {
      ModuleItem* item = pkg->items[i];
      if (item->kind == ModuleItemKind::kImportDecl)
        RecordUnitParamImport(pkg->name, item->import_item);
      BindImportConstants(pkg->items, item, cu_param_scope, reg.values);
      RegisterPackageEnumConstants(item, i, *unit, reg);
      RegisterOnePackageParam(item, reg);
    }
    RecordPackageExportConstants(*pkg, cu_param_scope, arena);
  }
}

std::string_view RegisterScopedTypedef(std::string_view scope_name,
                                       std::string_view type_name,
                                       const DataType& dtype,
                                       TypedefMap& typedefs, Arena& arena) {
  auto* qname = arena.Create<std::string>(std::string(scope_name) +
                                          "::" + std::string(type_name));
  typedefs[*qname] = dtype;
  return *qname;
}

void RegisterPackageTypedefs(
    CompilationUnit* unit, TypedefMap& typedefs,
    std::unordered_map<std::string_view, std::vector<Expr*>>& td_array_dims,
    Arena& arena) {
  for (auto* pkg : unit->packages) {
    for (auto* item : pkg->items) {
      if (item->kind != ModuleItemKind::kTypedef) continue;
      std::string_view key = RegisterScopedTypedef(
          pkg->name, item->name, PackageTypedefType(*item, *pkg, arena),
          typedefs, arena);
      if (!item->unpacked_dims.empty())
        td_array_dims[key] = item->unpacked_dims;
    }
  }
}

static void FoldPackageTypedefs(
    const CompilationUnit& unit, const ScopeMap& constants,
    TypedefMap& typedefs,
    std::unordered_map<std::string_view, std::vector<Expr*>>& td_array_dims,
    Arena& arena) {
  for (const PackageDecl* pkg : unit.packages) {
    const ScopeMap kInPackage = PackageConstants(constants, *pkg);
    for (const ModuleItem* item : pkg->items) {
      if (item->kind != ModuleItemKind::kTypedef) continue;
      const std::string kKey =
          std::string(pkg->name) + "::" + std::string(item->name);
      FoldTypeDims(typedefs.at(kKey), kInPackage, arena);
      FoldEnumValues(typedefs.at(kKey), kInPackage, arena);
      auto dims = td_array_dims.find(kKey);
      if (dims != td_array_dims.end())
        FoldUnpackedDims(dims->second, kInPackage, arena);
    }
  }
}

static bool DeclaresName(const std::vector<ModuleItem*>& items,
                         std::string_view name) {
  return std::ranges::any_of(
      items, [name](const ModuleItem* item) { return item->name == name; });
}

static DataType* NamedTypeOfItem(ModuleItem& item) {
  if (item.kind == ModuleItemKind::kTypedef) return &item.typedef_type;
  if (item.kind == ModuleItemKind::kParamDecl) return &item.data_type;
  return nullptr;
}

static void QualifyImportedTypedefNames(std::vector<ModuleItem*>& items,
                                        const CompilationUnit& unit) {
  for (size_t i = 0; i < items.size(); ++i) {
    DataType* type = NamedTypeOfItem(*items[i]);
    if (type == nullptr || type->kind != DataTypeKind::kNamed ||
        !type->scope_name.empty() || DeclaresName(items, type->type_name))
      continue;
    type->scope_name = ImportedTypeSource(items, i, type->type_name, unit);
  }
}

static void QualifyUnitImportedTypedefs(CompilationUnit* unit) {
  for (PackageDecl* pkg : unit->packages)
    QualifyImportedTypedefNames(pkg->items, *unit);
  QualifyImportedTypedefNames(unit->cu_items, *unit);
}

static void MarkPackageStagedArrays(CompilationUnit* unit) {
  for (auto* pkg : unit->packages) {
    std::unordered_set<std::string_view> array_typedefs;
    for (const auto* item : pkg->items) {
      if (item->kind == ModuleItemKind::kTypedef &&
          !item->unpacked_dims.empty())
        array_typedefs.insert(item->name);
    }
    for (auto* item : pkg->items) {
      if (item->kind == ModuleItemKind::kVarDecl &&
          item->data_type.kind == DataTypeKind::kNamed &&
          !item->unpacked_dims.empty() &&
          array_typedefs.contains(item->data_type.type_name)) {
        item->data_type.names_unpacked_array = true;
      }
    }
  }
}

static bool TakesScopeTypedefArray(const ModuleItem* item) {
  return item->kind == ModuleItemKind::kVarDecl &&
         item->unpacked_dims.empty() &&
         item->data_type.kind == DataTypeKind::kNamed &&
         item->data_type.scope_name.empty();
}

static void AdoptScopeTypedefArrays(const std::vector<ModuleItem*>& items,
                                    const PackageDecl* pkg, Arena& arena) {
  std::unordered_map<std::string_view, const ModuleItem*> array_typedefs;
  for (ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kTypedef &&
        !item->unpacked_dims.empty()) {
      array_typedefs[item->name] = item;
      continue;
    }
    if (!TakesScopeTypedefArray(item)) continue;
    auto found = array_typedefs.find(item->data_type.type_name);
    if (found == array_typedefs.end()) continue;
    const ModuleItem* td = found->second;
    bool was_const = item->data_type.is_const;
    item->data_type = pkg != nullptr ? PackageTypedefType(*td, *pkg, arena)
                                     : td->typedef_type;
    item->data_type.is_const = was_const;
    item->unpacked_dims = td->unpacked_dims;
  }
}

static void AdoptUnitTypedefArrays(CompilationUnit* unit, Arena& arena) {
  for (const PackageDecl* pkg : unit->packages)
    AdoptScopeTypedefArrays(pkg->items, pkg, arena);
  AdoptScopeTypedefArrays(unit->cu_items, nullptr, arena);
}

static void RegisterPackageClassTypedefs(const PackageDecl& pkg,
                                         const ClassTypedefTables& tables) {
  TypedefScopes scopes;
  for (const ModuleItem* item : pkg.items) {
    if (item->kind == ModuleItemKind::kTypedef) {
      EnterTypedefScope(scopes, *item, pkg.name);
    } else if (item->kind == ModuleItemKind::kClassDecl) {
      RegisterScopedClassTypedefKeys(
          item->class_decl,
          *tables.arena.Create<std::string>(std::string(pkg.name) +
                                            "::" + std::string(item->name)),
          scopes, tables);
    }
  }
}

void RegisterClassTypedefs(
    CompilationUnit* unit, TypedefMap& typedefs,
    std::unordered_map<std::string_view, std::vector<Expr*>>& td_array_dims,
    Arena& arena) {
  const ClassTypedefTables kTables{unit, typedefs, td_array_dims, arena};
  for (auto* cls : unit->classes) {
    RegisterClassTypedefKeys(cls, cls->name, kTables);
  }
  for (const PackageDecl* pkg : unit->packages) {
    RegisterPackageClassTypedefs(*pkg, kTables);
  }
}

void RegisterBuiltinClassNames(
    std::unordered_set<std::string_view>& class_names) {
  for (const StdPackageEntry& entry : StdPackageContents()) {
    if (entry.kind == StdPackageMemberKind::kClass) {
      class_names.insert(entry.name);
    }
  }
}

struct CuScope {
  const CompilationUnit& unit;
  std::unordered_set<std::string_view>& names;
  TypedefMap& typedefs;
  std::unordered_set<std::string_view>& aggregate_typedefs;
  std::unordered_set<std::string_view>& class_names;
  std::unordered_set<std::string_view>& parameterized_classes;
  ScopeMap& param_scope;
  ScopeMap values;
  DiagEngine& diag;
  Arena& arena;
};

void RegisterUnitParam(const ModuleItem* item, CuScope& scope) {
  RegisterUnitParamValue({.scope = {},
                          .name = item->name,
                          .value = item->init_expr,
                          .type = InUnitScope(item->data_type, scope.unit),
                          .dims = item->unpacked_dims,
                          .values = scope.values});
  if (!IsConstantExpr(item->init_expr, scope.values)) {
    scope.diag.Error(item->loc,
                     std::format("localparam '{}' initializer is not a "
                                 "constant expression",
                                 item->name),
                     Subclause("6.20.4"));
  }
  auto val =
      FoldDeclaredParamValue(item->init_expr, item->data_type, scope.values);
  if (val) {
    auto reading =
        TwoStateReading(item->init_expr, item->data_type, scope.values, *val);
    for (ScopeMap* bound : {&scope.values, &scope.param_scope}) {
      (*bound)[item->name] = *val;
      SetTwoStateReading(*bound, item->name, reading);
    }
  }
}

void ClassifyCuScopeItem(ModuleItem* item, CuScope& scope) {
  if (!item->name.empty()) scope.names.insert(item->name);
  BindImportConstants(scope.unit.cu_items, item, scope.param_scope,
                      scope.values);
  for (const RtlirEnumMember& m :
       BindEnumConstantsOfItem(item, scope.values, scope.arena)) {
    BindDeclaredConstant(scope.param_scope, m.name, m.value);
    const DataType kBase =
        InUnitScope(EnumBaseType(*m.enumeration), scope.unit);
    RegisterUnitEnumConstant(
        {.scope = {},
         .name = m.name,
         .written = m.written,
         .holds_four_states = Is4stateType(kBase, RegisteredTypedefsOrNone()),
         .module = nullptr,
         .module_scopes = nullptr});
  }
  if (item->kind == ModuleItemKind::kTypedef) {
    DataType type = item->typedef_type;
    FoldTypeDims(type, scope.values, scope.arena);
    scope.typedefs[item->name] = std::move(type);
    if (!item->unpacked_dims.empty())
      scope.aggregate_typedefs.insert(item->name);
  } else if (item->kind == ModuleItemKind::kClassDecl && item->class_decl) {
    scope.class_names.insert(item->class_decl->name);
    if (!item->class_decl->params.empty())
      scope.parameterized_classes.insert(item->class_decl->name);
  } else if (item->kind == ModuleItemKind::kParamDecl) {
    RegisterUnitParam(item, scope);
  }
}

static void RegisterUnitScopedType(
    const ModuleItem& item, TypedefMap& typedefs,
    std::unordered_map<std::string_view, std::vector<Expr*>>& td_array_dims,
    const NettypeTables& nettypes, Arena& arena) {
  if (item.kind == ModuleItemKind::kTypedef) {
    std::string_view key = RegisterScopedTypedef(
        "$unit", item.name, typedefs.at(item.name), typedefs, arena);
    if (!item.unpacked_dims.empty())
      td_array_dims[key] = td_array_dims.at(item.name);
  } else if (item.kind == ModuleItemKind::kNettypeDecl) {
    CopyNettype(item.name,
                *arena.Create<std::string>("$unit::" + std::string(item.name)),
                typedefs, nettypes);
  }
}

}  // namespace

void RecordNestedClassNames(const ClassDecl& cls, std::string_view scope,
                            std::unordered_set<std::string_view>& class_names,
                            Arena& arena) {
  for (const ClassMember* member : cls.members) {
    if (member->kind != ClassMemberKind::kClassDecl) continue;
    std::string_view key = *arena.Create<std::string>(
        std::string(scope) + "::" + std::string(member->nested_class->name));
    class_names.insert(key);
    RecordNestedClassNames(*member->nested_class, key, class_names, arena);
  }
}

namespace {

static void RegisterScopedClassNames(
    const CompilationUnit* unit,
    std::unordered_set<std::string_view>& class_names, Arena& arena) {
  auto record = [&](std::string_view scope, std::string_view name) {
    std::string_view key = *arena.Create<std::string>(std::string(scope) +
                                                      "::" + std::string(name));
    class_names.insert(key);
    return key;
  };
  for (const auto* pkg : unit->packages) {
    for (const auto* item : pkg->items) {
      if (item->kind != ModuleItemKind::kClassDecl || !item->class_decl)
        continue;
      RecordNestedClassNames(*item->class_decl,
                             record(pkg->name, item->class_decl->name),
                             class_names, arena);
    }
  }
  for (const auto* cls : unit->classes) {
    record("$unit", cls->name);
    RecordNestedClassNames(*cls, cls->name, class_names, arena);
  }
}

using ClassNameSet = std::unordered_set<std::string_view>;

struct HandleSizingTables {
  const TypedefMap& typedefs;
  const ClassNameSet& class_names;
  Arena& arena;
};

static void SizeDataItemHandleMembers(const std::vector<ModuleItem*>& items,
                                      std::string_view scope,
                                      const HandleSizingTables& tables) {
  for (ModuleItem* item : items) {
    if (item->kind != ModuleItemKind::kVarDecl) continue;
    SizeNestedClassHandleMembers(item->data_type, tables.typedefs,
                                 tables.class_names, tables.arena, scope);
  }
}

static void SizePropertyHandleMembers(ClassDecl& cls, std::string_view scope,
                                      const HandleSizingTables& tables) {
  for (ClassMember* member : cls.members) {
    if (member->kind == ClassMemberKind::kProperty) {
      SizeNestedClassHandleMembers(member->data_type, tables.typedefs,
                                   tables.class_names, tables.arena, scope);
    } else if (member->kind == ClassMemberKind::kClassDecl) {
      SizePropertyHandleMembers(*member->nested_class,
                                *tables.arena.Create<std::string>(
                                    std::string(scope) + "::" +
                                    std::string(member->nested_class->name)),
                                tables);
    }
  }
}

static void SizeUnitHandleMembers(CompilationUnit& unit,
                                  const HandleSizingTables& tables) {
  SizeDataItemHandleMembers(unit.cu_items, {}, tables);
  for (ClassDecl* cls : unit.classes)
    SizePropertyHandleMembers(*cls, cls->name, tables);
  for (PackageDecl* pkg : unit.packages) {
    SizeDataItemHandleMembers(pkg->items, pkg->name, tables);
    for (ModuleItem* item : pkg->items) {
      if (item->kind == ModuleItemKind::kClassDecl)
        SizePropertyHandleMembers(*item->class_decl, pkg->name, tables);
    }
  }
}

void RegisterCuClasses(
    CompilationUnit* unit, std::unordered_set<std::string_view>& class_names,
    std::unordered_set<std::string_view>& cu_scope_names,
    std::unordered_set<std::string_view>& parameterized_classes) {
  for (auto* cls : unit->classes) {
    class_names.insert(cls->name);
    cu_scope_names.insert(cls->name);
    if (!cls->params.empty()) parameterized_classes.insert(cls->name);
  }
}

void RegisterAnonymousProgramNames(
    CompilationUnit* unit, std::unordered_set<std::string_view>& names) {
  for (const auto* item : unit->cu_items) {
    if (item->from_anonymous_program) names.insert(item->name);
  }
  for (const auto* pkg : unit->packages) {
    for (const auto* item : pkg->items) {
      if (item->from_anonymous_program) names.insert(item->name);
    }
  }
  names.erase(std::string_view{});
}

}  // namespace

static std::string_view ClassScopeKey(const ClassDecl* cls,
                                      const ClassTypedefTables& tables) {
  for (const PackageDecl* pkg : tables.unit->packages) {
    for (const ModuleItem* item : pkg->items) {
      if (item->class_decl == cls) {
        return *tables.arena.Create<std::string>(std::string(pkg->name) +
                                                 "::" + std::string(cls->name));
      }
    }
  }
  return cls->name;
}

static void EnterInheritedTypedefScopes(const ClassDecl* cls,
                                        const ClassTypedefTables& tables,
                                        TypedefScopes& scopes) {
  std::vector<const ClassDecl*> bases;
  for (const ClassDecl* base = FindBaseClass(cls, tables.unit); base != nullptr;
       base = FindBaseClass(base, tables.unit)) {
    bases.push_back(base);
  }
  for (auto base = bases.rbegin(); base != bases.rend(); ++base) {
    const std::string_view kScope = ClassScopeKey(*base, tables);
    for (const auto* m : (*base)->members) {
      if (m->kind == ClassMemberKind::kTypedef)
        EnterTypedefScope(scopes, *m->typedef_item, kScope);
    }
  }
}

void RegisterScopedClassTypedefKeys(const ClassDecl* cls,
                                    std::string_view scope,
                                    TypedefScopes scopes,
                                    const ClassTypedefTables& tables) {
  EnterInheritedTypedefScopes(cls, tables, scopes);
  for (const auto* m : cls->members) {
    if (m->kind == ClassMemberKind::kTypedef && m->typedef_item != nullptr) {
      std::string_view key = RegisterScopedTypedef(
          scope, m->name,
          InTypedefScopes(m->typedef_item->typedef_type, scopes, tables.arena),
          tables.typedefs, tables.arena);
      EnterTypedefScope(scopes, *m->typedef_item, scope);
      if (!m->typedef_item->unpacked_dims.empty())
        tables.td_array_dims[key] = m->typedef_item->unpacked_dims;
    } else if (m->kind == ClassMemberKind::kClassDecl &&
               m->nested_class != nullptr) {
      auto* nested = tables.arena.Create<std::string>(
          std::string(scope) + "::" + std::string(m->nested_class->name));
      RegisterScopedClassTypedefKeys(m->nested_class, *nested, scopes, tables);
    }
  }
}

void RegisterClassTypedefKeys(const ClassDecl* cls, std::string_view scope,
                              const ClassTypedefTables& tables) {
  RegisterScopedClassTypedefKeys(cls, scope, {}, tables);
}

UdpDecl* FindUdpInLibrary(std::string_view library, std::string_view cell,
                          CompilationUnit* unit) {
  UdpDecl* prototype = nullptr;
  for (auto* udp : unit->udps) {
    if (udp->library != library || udp->name != cell) continue;
    if (!udp->is_extern) return udp;
    prototype = udp;
  }
  return prototype;
}

bool CellUseOverrideApplies(std::string_view src_lib, std::string_view name,
                            CompilationUnit* unit) {
  if (src_lib.empty()) return true;
  return FindCellInLibrary(src_lib, name, unit) != nullptr ||
         FindUdpInLibrary(src_lib, name, unit) != nullptr;
}

void Elaborator::RegisterCuScopeItems() {
  RegisterBuiltinClassNames(class_names_);
  TypedefRegistryGuard typedef_guard(&typedefs_, &aggregate_typedef_names_,
                                     &type_ref_compare_);
  ResolveUnitScopeTypeRefs(unit_, arena_, unit_scope_type_refs_);
  diag_.PushSuppress();
  TypeUnitScopeNames([this] { RegisterUnitScopeNames(); });
  diag_.PopSuppress();
  RegisterUnitScopeNames();
  RegisterUnitAndPackageNettypeNets();
  CheckClassParamDollarValues(unit_, {typedefs_, td_array_dims_, class_names_},
                              diag_);
  CheckUnitDollarOperands(*unit_, diag_);
  ResolveUnitScopeFormalTypes(unit_, typedefs_, arena_);
  all_typedefs_ = typedefs_;
  all_cu_param_scope_ = cu_param_scope_;
  all_td_array_dims_ = td_array_dims_;
}

void Elaborator::RegisterUnitScopeNames() {
  CuScope cu_scope{.unit = *unit_,
                   .names = cu_scope_names_,
                   .typedefs = typedefs_,
                   .aggregate_typedefs = aggregate_typedef_names_,
                   .class_names = class_names_,
                   .parameterized_classes = parameterized_class_names_,
                   .param_scope = cu_param_scope_,
                   .values = {},
                   .diag = diag_,
                   .arena = arena_};
  QualifyUnitImportedTypedefs(unit_);
  RegisterPackageTypedefs(unit_, typedefs_, td_array_dims_, arena_);
  RegisterPackageNettypes(
      unit_, typedefs_,
      {nettype_names_, nettype_resolve_funcs_, nettype_canonical_}, arena_);
  RegisterScopedClassNames(unit_, class_names_, arena_);
  MarkPackageStagedArrays(unit_);
  AdoptUnitTypedefArrays(unit_, arena_);
  RegisterPackageParams(unit_, cu_param_scope_, arena_);
  FoldPackageTypedefs(*unit_, cu_param_scope_, typedefs_, td_array_dims_,
                      arena_);
  cu_scope.values = cu_param_scope_;
  const auto kUnitClasses = ClassesByName(unit_->classes);
  const ParamClassRegistryGuard kUnitClassGuard(&kUnitClasses);
  const auto kPackageFunctions = PackageConstFuncs(unit_, arena_);
  const ConstFuncRegistryGuard kPackageFunctionGuard(&kPackageFunctions);
  const ConstFuncUnitGuard kUnitFunctionGuard(unit_);
  for (auto* item : unit_->cu_items) {
    if (item->kind == ModuleItemKind::kImportDecl)
      RecordUnitParamImport({}, item->import_item);
    ClassifyCuScopeItem(item, cu_scope);
    if (item->kind == ModuleItemKind::kTypedef &&
        !item->unpacked_dims.empty()) {
      std::vector<Expr*> dims = item->unpacked_dims;
      FoldUnpackedDims(dims, cu_scope.values, arena_);
      td_array_dims_[item->name] = std::move(dims);
    }
    if (item->kind == ModuleItemKind::kNettypeDecl) {
      typedefs_[item->name] = item->typedef_type;
      nettype_names_.insert(item->name);
      RegisterNettypeResolutionAndCanonical(item);
    }
    RegisterUnitScopedType(
        *item, typedefs_, td_array_dims_,
        {nettype_names_, nettype_resolve_funcs_, nettype_canonical_}, arena_);
  }
  RegisterCuClasses(unit_, class_names_, cu_scope_names_,
                    parameterized_class_names_);
  RegisterAnonymousProgramNames(unit_, anonymous_program_names_);
  RegisterClassTypedefs(unit_, typedefs_, td_array_dims_, arena_);
  SizeTypedefClassHandleMembers(typedefs_, class_names_, arena_);
  SizeUnitHandleMembers(*unit_, {typedefs_, class_names_, arena_});
  RegisterClassParams(unit_, cu_param_scope_, arena_, diag_);
  cu_param_scope_ = WithUnitScopedNames(std::move(cu_param_scope_), arena_);
  ForgetFoldedUnitParams();
}

static bool CellClauseSelects(std::string_view src_lib,
                              const ModuleDecl* found) {
  return src_lib.empty() || (found != nullptr && found->library == src_lib);
}

std::optional<ModuleDecl*> Elaborator::ResolveCellUseOverride(
    std::string_view name, const ModuleDecl* found) const {
  auto it = cell_clause_use_overrides_.find(std::string(name));
  if (it == cell_clause_use_overrides_.end()) return std::nullopt;
  const auto& ov = it->second;

  if (!CellClauseSelects(ov.src_lib, found)) return std::nullopt;

  std::string_view target_lib = ov.use_lib.empty()
                                    ? std::string_view(current_library_)
                                    : std::string_view(ov.use_lib);
  return FindCellInLibrary(target_lib, ov.use_cell, unit_);
}

std::optional<ModuleDecl*> Elaborator::ResolveInstanceBindOverride() const {
  if (config_inst_path_.empty()) return std::nullopt;
  for (const auto& [kPath, kUlib, kUcell] : instance_bind_overrides_) {
    if (kPath != config_inst_path_) continue;
    std::string_view target_lib = kUlib.empty()
                                      ? std::string_view(current_library_)
                                      : std::string_view(kUlib);
    return FindCellInLibrary(target_lib, kUcell, unit_);
  }
  return std::nullopt;
}

namespace {

std::string JoinLibraries(const std::vector<std::string>& libs) {
  std::string joined;
  for (const auto& lib : libs) {
    if (!joined.empty()) joined += ' ';
    joined += lib;
  }
  return joined;
}

}  // namespace

std::optional<std::pair<std::string, std::string>>
ElaboratorData::UseTargetInForce(CompilationUnit* unit, const std::string& path,
                                 std::string_view name) const {
  for (const auto& [kRulePath, kLib, kCell] : instance_use_overrides_) {
    if (kRulePath == path) return std::make_pair(kLib, kCell);
  }
  for (const auto& [kRulePath, kLib, kCell] : instance_bind_overrides_) {
    if (kRulePath != path) continue;
    return std::make_pair(kLib.empty() ? current_library_ : kLib, kCell);
  }
  auto it = cell_clause_use_overrides_.find(std::string(name));
  if (it != cell_clause_use_overrides_.end() &&
      CellUseOverrideApplies(it->second.src_lib, name, unit)) {
    const auto& ov = it->second;
    return std::make_pair(ov.use_lib.empty() ? current_library_ : ov.use_lib,
                          ov.use_cell);
  }
  return std::nullopt;
}

static std::pair<const std::vector<std::string>*, size_t> NearestLiblistRule(
    const std::string& inst_path,
    const std::vector<std::pair<std::string, std::vector<std::string>>>&
        overrides) {
  if (inst_path.empty()) return {nullptr, 0};
  const std::vector<std::string>* inherited = nullptr;
  size_t best_match_len = 0;
  for (const auto& [kRulePath, kLibs] : overrides) {
    bool matches = inst_path == kRulePath ||
                   (inst_path.size() > kRulePath.size() &&
                    inst_path.compare(0, kRulePath.size(), kRulePath) == 0 &&
                    inst_path[kRulePath.size()] == '.');
    if (matches && kRulePath.size() >= best_match_len) {
      inherited = &kLibs;
      best_match_len = kRulePath.size();
    }
  }
  return {inherited, best_match_len};
}

static const std::vector<std::string>* OwnInstanceLiblist(
    const std::string& inst_path,
    const std::vector<std::pair<std::string, std::vector<std::string>>>&
        overrides) {
  auto [libs, len] = NearestLiblistRule(inst_path, overrides);
  return len == inst_path.size() ? libs : nullptr;
}

void ElaboratorData::RecordCellClauseListBinding(std::string_view cell) {
  if (!in_config_elaboration_ || config_inst_path_.empty() ||
      OwnInstanceLiblist(config_inst_path_, instance_liblist_overrides_) !=
          nullptr) {
    return;
  }
  auto it = cell_clause_liblist_overrides_.find(std::string(cell));
  if (it == cell_clause_liblist_overrides_.end()) return;
  cell_liblist_bindings_.emplace_back(config_inst_path_, it->second);
}

bool ElaboratorData::ReportConfigRuleBindingNothing(CompilationUnit* unit,
                                                    const ModuleItem* item,
                                                    DiagEngine& diag) const {
  const std::string& path = config_inst_path_;
  std::string_view name = item->inst_module;
  if (auto use = UseTargetInForce(unit, path, name)) {
    diag.Error(item->loc,
               std::format("unknown module '{}': the configuration binds "
                           "instance '{}' to {}.{}, and library '{}' holds "
                           "no cell '{}'",
                           name, path, use->first, use->second, use->first,
                           use->second),
               Subclause("33.4.1.6"));
    return true;
  }
  const std::vector<std::string>* libs = SelectedLiblist(name);
  std::string_view which = "library list";
  if (libs == nullptr &&
      SelectedLibraryListInForce(library_order_, library_order_strict_)) {
    libs = &library_order_;
    which = "default library list";
  }
  const std::vector<std::string> kParentLibrary{current_library_};
  if (in_config_elaboration_ && !current_library_.empty() &&
      (libs == nullptr || libs->empty())) {
    libs = &kParentLibrary;
    which = "parent cell's library";
  }
  if (libs == nullptr) return false;
  diag.Error(
      item->loc,
      std::format("unknown module '{}': the configuration's {} ({}) holds "
                  "no cell '{}' for instance '{}'",
                  name, which, JoinLibraries(*libs), name, path),
      Subclause("33.4.1.5"));
  return true;
}

std::string HierInstancePath(std::string_view parent, const HierPath& gen_steps,
                             std::string_view inst_name) {
  std::string path(parent);
  auto level = [&path](std::string_view name) {
    if (!path.empty()) path.push_back('.');
    path.append(name);
  };
  for (const auto& step : gen_steps) {
    level(step.name);
    if (step.has_index) path += std::format("[{}]", step.index);
  }
  level(inst_name);
  return path;
}

static ModuleDecl* PickCandidateByGlobalOrder(
    std::vector<ModuleDecl*> candidates,
    const std::vector<std::string>& library_order, bool library_order_strict) {
  if (SelectedLibraryListInForce(library_order, library_order_strict) &&
      !candidates.empty()) {
    candidates = FilterCandidatesByLibrary(candidates, library_order);
  }
  if (candidates.empty()) return nullptr;
  return PickByLibraryOrder(candidates, library_order);
}

const std::vector<std::string>* ElaboratorData::SelectedLiblist(
    std::string_view name) const {
  if (const auto* own =
          OwnInstanceLiblist(config_inst_path_, instance_liblist_overrides_)) {
    return own;
  }
  if (auto it = cell_clause_liblist_overrides_.find(std::string(name));
      it != cell_clause_liblist_overrides_.end()) {
    return &it->second;
  }
  auto [inst, inst_len] =
      NearestLiblistRule(config_inst_path_, instance_liblist_overrides_);
  auto [cell, cell_len] =
      NearestLiblistRule(config_inst_path_, cell_liblist_bindings_);
  return cell_len > inst_len ? cell : inst;
}

ModuleDecl* Elaborator::FindModule(std::string_view name) const {
  if (auto hit = FindInstanceUseOverride(config_inst_path_,
                                         instance_use_overrides_, unit_);
      hit.has_value()) {
    return *hit;
  }

  if (auto hit = ResolveInstanceBindOverride(); hit.has_value()) {
    return *hit;
  }

  ModuleDecl* found = SearchModule(name);
  if (auto hit = ResolveCellUseOverride(name, found); hit.has_value()) {
    return *hit;
  }
  return found;
}

ModuleDecl* Elaborator::SearchModule(std::string_view name) const {
  ModuleDecl* extern_decl = nullptr;
  std::vector<ModuleDecl*> candidates;
  CollectModuleCandidates(name, unit_, candidates, extern_decl);

  const std::vector<std::string>* override_liblist = SelectedLiblist(name);
  const std::vector<std::string> kParentLibrary{current_library_};
  if (in_config_elaboration_ && !current_library_.empty() &&
      (override_liblist != nullptr
           ? override_liblist->empty()
           : !SelectedLibraryListInForce(library_order_,
                                         library_order_strict_))) {
    override_liblist = &kParentLibrary;
  }

  bool selected_list_governed =
      SelectedLibraryListInForce(library_order_, library_order_strict_);
  if (override_liblist != nullptr) {
    candidates = FilterCandidatesByLibrary(candidates, *override_liblist);
    if (!candidates.empty()) {
      return PickByLibraryOrder(candidates, *override_liblist);
    }
    return extern_decl;
  }
  if (ModuleDecl* picked = PickCandidateByGlobalOrder(
          std::move(candidates), library_order_, library_order_strict_)) {
    return picked;
  }
  if (extern_decl) return extern_decl;
  if (selected_list_governed) return nullptr;

  return FindNonModuleDesign(name, unit_);
}

ModuleDecl* Elaborator::FindDesignCell(std::string_view library,
                                       std::string_view cell) const {
  if (library.empty()) return FindModule(cell);
  return FindCellInLibrary(library, cell, unit_);
}

ModuleDecl* Elaborator::FindModuleInScope(std::string_view name) const {
  auto it = nested_module_decls_.find(name);
  if (it != nested_module_decls_.end()) return it->second;
  auto outer = enclosing_nested_decls_.find(name);
  if (outer != enclosing_nested_decls_.end()) return outer->second;
  return FindModule(name);
}

}  // namespace delta
