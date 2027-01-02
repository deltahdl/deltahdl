#pragma once

#include <algorithm>
#include <cstddef>
#include <deque>
#include <functional>
#include <initializer_list>
#include <limits>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/class_member_names.h"
#include "elaborator/local_type_sites.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"

namespace delta {

class DiagEngine;
struct ClassDecl;
struct TypeShapeTables;
struct CompilationUnit;
struct Expr;
struct ModuleItem;
struct Stmt;

struct DeclaredVar {
  const DataType* type = nullptr;
  const std::vector<Expr*>* unpacked = nullptr;
  const TypeSite* site = nullptr;
  std::size_t end = std::numeric_limits<std::size_t>::max();

  std::size_t Dims() const {
    return unpacked == nullptr ? 0 : unpacked->size();
  }
};

struct UnitVars {
  TypeSite site = {};
  std::unordered_map<std::string_view, DeclaredVar> vars = {};
};

struct DataScope {
  const std::function<bool(std::string_view)>& visible;
  const CompilationUnit& unit;
  const std::vector<ModuleItem*>& items;
  std::unordered_map<std::string_view, DeclaredVar> module_vars = {};
  std::unordered_map<std::string_view, DeclaredVar> properties = {};
  std::unordered_set<std::string_view> module = {};
  std::vector<std::pair<std::string_view, DeclaredVar>> blocks = {};
  std::unordered_set<std::string_view> uncallable = {};
  std::unordered_set<std::string_view> subroutines = {};
  std::deque<std::string> numbered_names = {};
  SiteKind site = SiteKind::kModule;
  std::unordered_set<std::string_view> local_types = {};
  std::shared_ptr<const SoleClassIndex> classes = nullptr;
  const ClassDecl* cls = nullptr;
  LocalTypeSites local_sites = {};
  const Expr* statement_call = nullptr;
  std::shared_ptr<const UnitVars> unit_vars = nullptr;
  bool array_methods_only = false;
  bool in_generate = false;
  bool in_module_process = false;
  const TypeShapeTables* tables = nullptr;
  const std::unordered_set<std::string_view>* type_parameters = nullptr;
  std::size_t walked = std::numeric_limits<std::size_t>::max();

  TypeSite Site() const {
    return {.items = &items,
            .end = std::min(walked, items.size()),
            .kind = site,
            .outer = nullptr,
            .actuals = nullptr,
            .type_parameters = type_parameters};
  }

  TypeSite SiteOf(const DeclaredVar& var) const {
    TypeSite declared = var.site != nullptr ? *var.site : Site();
    declared.end = std::min(declared.end, var.end);
    return declared;
  }

  void WalkTo(std::size_t item) {
    if (local_sites.Innermost() == nullptr) {
      walked = item;
    } else {
      local_sites.WalkTo(item);
    }
  }

  bool Names(std::string_view name) const {
    return module.contains(name) ||
           std::ranges::any_of(blocks, [name](const auto& declared) {
             return declared.first == name;
           });
  }

  const DeclaredVar* Declared(std::string_view name) const {
    for (auto it = blocks.rbegin(); it != blocks.rend(); ++it) {
      if (it->first == name) return &it->second;
    }
    for (const auto* vars : {&properties, &module_vars}) {
      const auto kFound = vars->find(name);
      if (kFound != vars->end()) return &kFound->second;
    }
    return nullptr;
  }

  const DeclaredVar* DeclaredBy(const Expr& name) const;

  bool NamesData(const Expr& name) const;

  const DeclaredVar* Property(std::string_view name) const {
    const auto kFound = properties.find(name);
    return kFound == properties.end() ? nullptr : &kFound->second;
  }
};

inline constexpr std::string_view kStringMethods[] = {
    "len",      "putc",   "getc",   "toupper", "tolower", "compare",
    "icompare", "substr", "atoi",   "atohex",  "atooct",  "atobin",
    "atoreal",  "itoa",   "hextoa", "octtoa",  "bintoa",  "realtoa"};

const ClassDecl* ClassNamed(const DataScope& scope, const DeclaredVar& var,
                            std::size_t selects);

const Expr& SelectRoot(const Expr& e, std::size_t& selects);

const ClassDecl* ClassOfHandle(const Expr& e, const DataScope& scope);

const ClassMember* ChainMember(const ClassDecl& cls, ClassMemberKind kind,
                               std::string_view name, const DataScope& scope);

void ReportVoidOperand(const Expr& e, const DataScope& scope, DiagEngine& diag);

void ReportVoidOperandsIn(const Expr* e, const DataScope& scope,
                          DiagEngine& diag);

SitedType HeldPropertyType(const Expr& access, const DataScope& scope);

DataTypeKind AppliedValueKind(const Expr& value, const DataScope& scope);

void ReportArrayMethodCalls(const Expr* e, const DataScope& scope,
                            DiagEngine& diag);

void ReportNoBuiltInMethod(const Expr& access, const DataScope& scope,
                           DiagEngine& diag);

SitedType DeclaredType(const Expr& root, const DataScope& scope);

void ReportMissingMembersIn(const Expr* e, DataScope& scope, DiagEngine& diag);

void ReportMissingMembersOf(ModuleItem& item, DataScope& scope,
                            DiagEngine& diag);

void ReportMissingMembersOfAssertion(const Stmt& stmt, DataScope& scope,
                                     DiagEngine& diag);

}  // namespace delta
