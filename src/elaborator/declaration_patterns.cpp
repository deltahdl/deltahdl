#include "elaborator/declaration_patterns.h"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using DimsMap = std::unordered_map<std::string_view, std::vector<Expr*>>;
using VarTypes = std::unordered_map<std::string_view, DataTypeKind>;

class ScopeTables {
 public:
  explicit ScopeTables(const DeclPatternScope& outer) : outer_(outer) {}

  void DeclareTypedef(const ModuleItem& td) { typedef_items_.push_back(&td); }

  void DeclareVariable(std::string_view name, DataTypeKind kind) {
    variables_.emplace_back(name, kind);
  }

  void DeclareParameter(std::string_view name, const DataType& type,
                        const Expr* value) {
    parameters_.push_back({name, type, value});
  }

  DeclPatternScope View() {
    if (!built_) {
      built_ = true;
      Build();
    }
    return {typedefs_ ? *typedefs_ : outer_.typedefs,
            td_array_dims_ ? *td_array_dims_ : outer_.td_array_dims,
            var_types_ ? *var_types_ : outer_.var_types,
            constants_ ? PatternConstants{*constants_, *constants_}
                       : outer_.constants};
  }

 private:
  struct Parameter {
    std::string_view name;
    const DataType& type;
    const Expr* value;
  };

  void Build() {
    for (const ModuleItem* td : typedef_items_) AddTypedef(*td);
    BuildConstants();
    if (variables_.empty()) return;
    var_types_ = outer_.var_types;
    for (const auto& [kName, kKind] : variables_) (*var_types_)[kName] = kKind;
  }

  void BuildConstants() {
    if (parameters_.empty() && variables_.empty()) return;
    ScopeMap constants = outer_.constants.of_type;
    for (const auto& [kName, kKind] : variables_) constants.erase(kName);
    for (const Parameter& param : parameters_) {
      std::optional<int64_t> value;
      if (param.value != nullptr)
        value = FoldDeclaredParamValue(param.value, param.type, constants);
      constants.erase(param.name);
      if (value) constants.emplace(param.name, *value);
    }
    constants_ = std::move(constants);
  }

  void AddTypedef(const ModuleItem& td) {
    if (!typedefs_) typedefs_ = outer_.typedefs;
    (*typedefs_)[td.name] = td.typedef_type;
    if (td.unpacked_dims.empty()) return;
    if (!td_array_dims_) td_array_dims_ = outer_.td_array_dims;
    (*td_array_dims_)[td.name] = td.unpacked_dims;
  }

  const DeclPatternScope& outer_;
  std::vector<const ModuleItem*> typedef_items_;
  std::vector<std::pair<std::string_view, DataTypeKind>> variables_;
  std::vector<Parameter> parameters_;
  std::optional<TypedefMap> typedefs_;
  std::optional<DimsMap> td_array_dims_;
  std::optional<VarTypes> var_types_;
  std::optional<ScopeMap> constants_;
  bool built_ = false;
};

bool HoldsPattern(const Expr* init) {
  return init != nullptr && (init->kind == ExprKind::kAssignmentPattern ||
                             init->kind == ExprKind::kCast);
}

void CheckSite(const DeclPatternSite& site, ScopeTables& tables,
               const DeclPatternRules& rules) {
  if (HoldsPattern(site.init))
    CheckDeclPattern(site, tables.View(), rules, false);
}

struct HeaderParams {
  const std::vector<std::pair<std::string_view, Expr*>>& params;
  const std::vector<DataType>& types;
  const DimsMap& dims;
  const std::unordered_set<std::string_view>& overridden;
};

void CheckHeaderParamPatterns(const HeaderParams& header, ScopeTables& tables,
                              const DeclPatternRules& rules) {
  static const std::vector<Expr*> kNoDims;
  for (size_t i = 0; i < header.params.size(); ++i) {
    const auto& [kName, kValue] = header.params[i];
    if (kValue == nullptr || header.overridden.count(kName) != 0) continue;
    auto dims = header.dims.find(kName);
    const bool kHasDims = dims != header.dims.end();
    CheckSite({kValue, header.types[i], kHasDims ? dims->second : kNoDims,
               kValue->range.start},
              tables, rules);
  }
}

const std::vector<Expr*>* TypedefArrayDims(const DeclPatternSite& site,
                                           const DeclPatternScope& scope) {
  if (!site.dims.empty() || site.type.kind != DataTypeKind::kNamed)
    return nullptr;
  auto dims = scope.td_array_dims.find(TypeChainKey(site.type));
  return dims == scope.td_array_dims.end() ? nullptr : &dims->second;
}

bool DeclaresData(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kVarDecl ||
         item.kind == ModuleItemKind::kParamDecl;
}

void DeclareClassParameters(const ClassDecl& cls, ScopeTables& tables) {
  for (size_t i = 0; i < cls.params.size(); ++i) {
    const auto& [kName, kValue] = cls.params[i];
    tables.DeclareParameter(
        kName, cls.param_types[i],
        cls.localparam_port_names.contains(kName) ? kValue : nullptr);
  }
  for (const ClassMember* member : cls.members) {
    if (member->is_param) {
      tables.DeclareParameter(member->name, member->data_type,
                              member->init_expr);
    }
  }
}

void CheckClassMembers(const ClassDecl& cls, ScopeTables& tables,
                       const DeclPatternRules& rules) {
  for (const ClassMember* member : cls.members) {
    if (member->kind == ClassMemberKind::kProperty) {
      CheckSite({member->init_expr, member->data_type, member->unpacked_dims,
                 member->loc},
                tables, rules);
    }
    if (member->kind == ClassMemberKind::kClassDecl)
      CheckClassDeclPatterns(*member->nested_class, tables.View(), rules);
  }
}

std::string PackageMemberKey(std::string_view pkg, std::string_view name) {
  return std::string(pkg) + "::" + std::string(name);
}

void AdoptType(std::string_view name, const std::string& key,
               const DeclPatternTypes& all, ScopeTypeTables& tables) {
  tables.typedefs.insert_or_assign(name, all.typedefs.at(key));
  auto dims = all.td_array_dims.find(key);
  if (dims == all.td_array_dims.end()) {
    tables.td_array_dims.erase(name);
    return;
  }
  tables.td_array_dims.insert_or_assign(name, dims->second);
}

const PackageDecl* PackageNamed(const CompilationUnit& unit,
                                std::string_view name) {
  for (const PackageDecl* pkg : unit.packages) {
    if (pkg->name == name) return pkg;
  }
  return nullptr;
}

bool ImportReaches(const ImportItem& imp, std::string_view name,
                   const std::unordered_set<std::string_view>& declared) {
  return imp.is_wildcard ? !declared.contains(name) : name == imp.item_name;
}

void AdoptImport(const ImportItem& imp, const CompilationUnit& unit,
                 const std::unordered_set<std::string_view>& declared,
                 const DeclPatternTypes& all, ScopeTypeTables& tables) {
  const PackageDecl* pkg = PackageNamed(unit, imp.package_name);
  if (pkg == nullptr) return;
  for (const ModuleItem* item : pkg->items) {
    if (item->kind == ModuleItemKind::kTypedef &&
        ImportReaches(imp, item->name, declared)) {
      AdoptType(item->name, PackageMemberKey(pkg->name, item->name), all,
                tables);
    }
  }
}

}  // namespace

ScopeTypeTables TypesVisibleIn(const std::vector<ModuleItem*>& items,
                               std::string_view scope,
                               const CompilationUnit& unit,
                               const DeclPatternTypes& all) {
  ScopeTypeTables tables{.typedefs = all.typedefs,
                         .td_array_dims = all.td_array_dims};
  std::unordered_set<std::string_view> declared;
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kTypedef) declared.insert(item->name);
  }
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kImportDecl)
      AdoptImport(item->import_item, unit, declared, all, tables);
  }
  if (scope.empty()) return tables;
  for (std::string_view name : declared)
    AdoptType(name, PackageMemberKey(scope, name), all, tables);
  return tables;
}

void CheckDeclPattern(const DeclPatternSite& site,
                      const DeclPatternScope& scope,
                      const DeclPatternRules& rules, bool includes_unions) {
  if (site.init == nullptr) return;
  const ArrayPatternCheck kCheck{scope.typedefs, rules.aggregate_typedefs,
                                 scope.var_types, scope.constants, rules.diag};
  if (const auto* td_dims = TypedefArrayDims(site, scope)) {
    kCheck.Check(site.init, scope.typedefs.at(TypeChainKey(site.type)),
                 *td_dims, site.loc);
    return;
  }
  kCheck.Check(site.init, site.type, site.dims, site.loc);
  if (site.dims.empty()) {
    const StructPatternTarget kTarget{scope.typedefs, scope.constants, site.loc,
                                      rules.diag};
    if (includes_unions)
      CheckStructOrUnionPatternFor(site.init, &site.type, kTarget);
    else
      CheckStructPatternFor(site.init, &site.type, kTarget);
  }
}

void CheckScopeDeclPatterns(const std::vector<ModuleItem*>& items,
                            const std::vector<ClassDecl*>& classes,
                            const DeclPatternScope& outer,
                            const DeclPatternRules& rules) {
  ScopeTables tables(outer);
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kTypedef) tables.DeclareTypedef(*item);
    if (item->kind == ModuleItemKind::kVarDecl)
      tables.DeclareVariable(item->name, item->data_type.kind);
  }
  for (const ModuleItem* item : items) {
    if (DeclaresData(*item)) {
      CheckSite(
          {item->init_expr, item->data_type, item->unpacked_dims, item->loc},
          tables, rules);
    }
    if (item->kind == ModuleItemKind::kClassDecl)
      CheckClassDeclPatterns(*item->class_decl, tables.View(), rules);
  }
  for (const ClassDecl* cls : classes)
    CheckClassDeclPatterns(*cls, tables.View(), rules);
}

void CheckClassDeclPatterns(const ClassDecl& cls, const DeclPatternScope& outer,
                            const DeclPatternRules& rules) {
  ScopeTables tables(outer);
  for (const ClassMember* member : cls.members) {
    if (member->kind == ClassMemberKind::kTypedef)
      tables.DeclareTypedef(*member->typedef_item);
    if (member->kind == ClassMemberKind::kProperty && !member->is_param)
      tables.DeclareVariable(member->name, member->data_type.kind);
  }
  DeclareClassParameters(cls, tables);
  static const std::unordered_set<std::string_view> kNoOverrides;
  CheckHeaderParamPatterns(
      {cls.params, cls.param_types, cls.param_port_unpacked_dims, kNoOverrides},
      tables, rules);
  CheckClassMembers(cls, tables, rules);
}

void CheckModuleDeclPatterns(
    const ModuleDecl& decl,
    const std::unordered_set<std::string_view>& overridden,
    const DeclPatternScope& scope, const DeclPatternRules& rules) {
  ScopeTables tables(scope);
  CheckHeaderParamPatterns({decl.params, decl.param_types,
                            decl.param_port_unpacked_dims, overridden},
                           tables, rules);
  for (const ModuleItem* item : decl.items) {
    if (item->kind == ModuleItemKind::kClassDecl)
      CheckClassDeclPatterns(*item->class_decl, scope, rules);
  }
}

void CheckOverridePattern(const RtlirParamDecl& pd, const ScopeMap& constants,
                          const DeclPatternTypes& types,
                          const DeclPatternRules& rules) {
  if (pd.decl_type == nullptr || pd.override_expr == nullptr) return;
  static const std::vector<Expr*> kNoDims;
  const VarTypes kNoVariables;
  CheckDeclPattern({pd.override_expr, *pd.decl_type,
                    pd.unpacked_dims != nullptr ? *pd.unpacked_dims : kNoDims,
                    pd.override_expr->range.start},
                   {types.typedefs,
                    types.td_array_dims,
                    kNoVariables,
                    {constants, pd.override_scope}},
                   rules, false);
}

void CheckClassArgumentPattern(const ClassDecl& cls, std::string_view param,
                               const Expr* value, const DeclPatternScope& scope,
                               const DeclPatternRules& rules) {
  static const std::vector<Expr*> kNoDims;
  for (size_t i = 0; i < cls.params.size(); ++i) {
    if (cls.params[i].first != param) continue;
    auto dims = cls.param_port_unpacked_dims.find(param);
    const bool kHasDims = dims != cls.param_port_unpacked_dims.end();
    CheckDeclPattern({value, cls.param_types[i],
                      kHasDims ? dims->second : kNoDims, value->range.start},
                     scope, rules, false);
    return;
  }
}

}  // namespace delta
