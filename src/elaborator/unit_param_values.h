#pragma once

#include <cstddef>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "parser/ast_type.h"

namespace delta {

struct ClassDecl;
struct Expr;
struct ImportItem;
struct ModuleItem;
struct RtlirModule;

struct UnitParamValue {
  const Expr* value = nullptr;
  DataType type;
  const std::vector<Expr*>* dims = nullptr;
  ScopeMap scope;
  std::string_view prefix;
  bool holds_four_states = false;
  const RtlirModule* module = nullptr;
  GenBlockPrefixes module_scopes;
  bool is_enum_constant = false;
  std::size_t place = 0;
  mutable std::optional<ConstVal> folded = {};
  mutable std::optional<ConstVal> folded_in_two_states = {};
  mutable std::optional<bool> holds_xz = {};
};

struct UnitParamImport {
  std::string_view package_name;
  std::string_view item_name;
  bool is_wildcard = false;
};

struct NamesAroundClass {
  TypedefMap typedefs;
  std::unordered_set<std::string_view> aggregate_typedefs;
  std::unordered_map<std::string_view, std::vector<Expr*>> typedef_dims;
  std::unordered_map<std::string_view, const ModuleItem*> functions;
  std::unordered_map<std::string_view, const ClassDecl*> classes;
};

struct ClassDeclarationScope {
  ScopeMap values;
  const RtlirModule* module = nullptr;
  GenBlockPrefixes module_scopes;
  std::shared_ptr<const NamesAroundClass> names;
};

using ClassDeclarationScopes =
    std::map<std::pair<const ClassDecl*, const RtlirModule*>,
             ClassDeclarationScope>;

struct UnitParamValues {
  std::unordered_map<std::string, UnitParamValue> declared;
  std::unordered_map<std::string, std::vector<UnitParamImport>> imports;
  std::unordered_map<std::string, std::size_t> scope_sizes;
  ClassDeclarationScopes class_scopes;
};

class UnitParamValueGuard {
 public:
  explicit UnitParamValueGuard(UnitParamValues& params);
  ~UnitParamValueGuard();
  UnitParamValueGuard(const UnitParamValueGuard&) = delete;
  UnitParamValueGuard& operator=(const UnitParamValueGuard&) = delete;
  UnitParamValueGuard(UnitParamValueGuard&&) = delete;
  UnitParamValueGuard& operator=(UnitParamValueGuard&&) = delete;

 private:
  UnitParamValues* prev_;
};

class UnitNamePrefixGuard {
 public:
  explicit UnitNamePrefixGuard(std::string_view prefix);
  ~UnitNamePrefixGuard();
  UnitNamePrefixGuard(const UnitNamePrefixGuard&) = delete;
  UnitNamePrefixGuard& operator=(const UnitNamePrefixGuard&) = delete;
  UnitNamePrefixGuard(UnitNamePrefixGuard&&) = delete;
  UnitNamePrefixGuard& operator=(UnitNamePrefixGuard&&) = delete;

 private:
  std::string_view prev_;
};

std::string_view CurrentUnitNamePrefix();

class LaterUnitNamesHiddenGuard {
 public:
  explicit LaterUnitNamesHiddenGuard(const UnitParamValue& judged);
  ~LaterUnitNamesHiddenGuard();
  LaterUnitNamesHiddenGuard(const LaterUnitNamesHiddenGuard&) = delete;
  LaterUnitNamesHiddenGuard& operator=(const LaterUnitNamesHiddenGuard&) =
      delete;
  LaterUnitNamesHiddenGuard(LaterUnitNamesHiddenGuard&&) = delete;
  LaterUnitNamesHiddenGuard& operator=(LaterUnitNamesHiddenGuard&&) = delete;

 private:
  std::string_view prev_scope_;
  std::size_t prev_place_;
};

struct UnitParamSource {
  std::string_view scope;
  std::string_view name;
  const Expr* value;
  const DataType& type;
  const std::vector<Expr*>& dims;
  const ScopeMap& values;
  const RtlirModule* module = nullptr;
  const GenBlockPrefixes* module_scopes = nullptr;
  const TypedefMap* typedefs = nullptr;
};

void RegisterUnitParamValue(const UnitParamSource& source);

struct UnitEnumConstantSource {
  std::string_view scope;
  std::string_view name;
  const Expr* written = nullptr;
  bool holds_four_states = false;
  const RtlirModule* module = nullptr;
  const GenBlockPrefixes* module_scopes = nullptr;
};

void RegisterUnitEnumConstant(const UnitEnumConstantSource& source);

void RecordClassDeclarationScope(const ClassDecl& cls,
                                 ClassDeclarationScope scope);

const ClassDeclarationScope* FindClassDeclarationScope(const ClassDecl& cls);

void ForgetFoldedUnitParams();

void RecordUnitParamImport(std::string_view importer, const ImportItem& item);

void RecordUnitParamExport(std::string_view exporter, std::string_view origin,
                           std::string_view name);

std::vector<std::string_view> UnitParamNamesImported(const ImportItem& item);

const UnitParamValue* FindUnitParamValue(std::string_view key);

const UnitParamValue* FindUnitParamValueImported(const UnitParamImport& imp,
                                                 std::string_view name);

const UnitParamValue* FindUnitParamValueOwn(std::string_view name);

const UnitParamValue* FindUnitParamValueInTheCompilationUnit(
    std::string_view name);

}  // namespace delta
