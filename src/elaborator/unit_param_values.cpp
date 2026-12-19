#include "elaborator/unit_param_values.h"

#include <cstddef>
#include <limits>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/type_eval.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static UnitParamValues* g_unit_param_values = nullptr;

static std::string_view g_unit_name_prefix;

static std::string_view g_judged_scope;

static std::size_t g_judged_place = std::numeric_limits<std::size_t>::max();

static UnitParamValues& InstalledParams() {
  static UnitParamValues outside_elaboration;
  return g_unit_param_values != nullptr ? *g_unit_param_values
                                        : outside_elaboration;
}

UnitParamValueGuard::UnitParamValueGuard(UnitParamValues& params)
    : prev_(std::exchange(g_unit_param_values, &params)) {}

UnitParamValueGuard::~UnitParamValueGuard() { g_unit_param_values = prev_; }

UnitNamePrefixGuard::UnitNamePrefixGuard(std::string_view prefix)
    : prev_(std::exchange(g_unit_name_prefix, prefix)) {}

UnitNamePrefixGuard::~UnitNamePrefixGuard() { g_unit_name_prefix = prev_; }

std::string_view CurrentUnitNamePrefix() { return g_unit_name_prefix; }

LaterUnitNamesHiddenGuard::LaterUnitNamesHiddenGuard(
    const UnitParamValue& judged)
    : prev_scope_(std::exchange(g_judged_scope, judged.prefix)),
      prev_place_(std::exchange(g_judged_place, judged.place)) {}

LaterUnitNamesHiddenGuard::~LaterUnitNamesHiddenGuard() {
  g_judged_scope = prev_scope_;
  g_judged_place = prev_place_;
}

static std::string UnitKey(std::string_view scope, std::string_view name) {
  if (scope.empty()) return std::string(name);
  return std::string(scope) + "." + std::string(name);
}

static std::size_t PlaceInScope(std::string_view scope, std::string_view name) {
  UnitParamValues& params = InstalledParams();
  auto it = params.declared.find(UnitKey(scope, name));
  if (it != params.declared.end()) return it->second.place;
  return params.scope_sizes[std::string(scope)]++;
}

static DataType RecordedType(const UnitParamSource& source) {
  if (!TakesItsTypeFromItsValue(source.type) || !HasRealOperand(source.value))
    return source.type;
  DataType real;
  real.kind = DataTypeKind::kReal;
  return real;
}

void RegisterUnitParamValue(const UnitParamSource& source) {
  UnitParamValue param;
  param.value = source.value;
  param.type = RecordedType(source);
  param.dims = source.dims.empty() ? nullptr : &source.dims;
  param.scope = source.values;
  param.prefix = source.scope;
  param.place = PlaceInScope(source.scope, source.name);
  param.holds_four_states = Is4stateType(
      param.type, source.typedefs != nullptr ? *source.typedefs
                                             : RegisteredTypedefsOrNone());
  param.module = source.module;
  if (source.module_scopes != nullptr)
    param.module_scopes = *source.module_scopes;
  InstalledParams().declared[UnitKey(source.scope, source.name)] =
      std::move(param);
}

void RegisterUnitEnumConstant(const UnitEnumConstantSource& source) {
  UnitParamValue constant;
  constant.value = source.written;
  constant.prefix = source.scope;
  constant.place = PlaceInScope(source.scope, source.name);
  constant.holds_four_states = source.holds_four_states;
  constant.module = source.module;
  if (source.module_scopes != nullptr)
    constant.module_scopes = *source.module_scopes;
  constant.is_enum_constant = true;
  InstalledParams().declared[UnitKey(source.scope, source.name)] =
      std::move(constant);
}

void RecordClassDeclarationScope(const ClassDecl& cls,
                                 ClassDeclarationScope scope) {
  const std::pair<const ClassDecl*, const RtlirModule*> kDeclared{&cls,
                                                                  scope.module};
  InstalledParams().class_scopes.insert_or_assign(kDeclared, std::move(scope));
}

const ClassDeclarationScope* FindClassDeclarationScope(const ClassDecl& cls) {
  const ClassDeclarationScopes& scopes = InstalledParams().class_scopes;
  auto at = scopes.find({&cls, RegisteredModule()});
  if (at == scopes.end()) at = scopes.find({&cls, nullptr});
  return at == scopes.end() ? nullptr : &at->second;
}

void ForgetFoldedUnitParams() {
  for (auto& [kKey, param] : InstalledParams().declared) {
    param.folded.reset();
    param.folded_in_two_states.reset();
    param.holds_xz.reset();
  }
}

void RecordUnitParamImport(std::string_view importer, const ImportItem& item) {
  InstalledParams().imports[std::string(importer)].push_back(
      UnitParamImport{item.package_name, item.item_name, item.is_wildcard});
}

void RecordUnitParamExport(std::string_view exporter, std::string_view origin,
                           std::string_view name) {
  auto& declared = InstalledParams().declared;
  auto it = declared.find(UnitKey(origin, name));
  if (it == declared.end()) return;
  UnitParamValue value = it->second;
  declared.try_emplace(UnitKey(exporter, name), std::move(value));
}

std::vector<std::string_view> UnitParamNamesImported(const ImportItem& item) {
  std::vector<std::string_view> names;
  const std::string kPrefix = UnitKey(item.package_name, {});
  for (const auto& entry : InstalledParams().declared) {
    std::string_view key = entry.first;
    if (entry.second.is_enum_constant || !key.starts_with(kPrefix)) continue;
    std::string_view name = key.substr(kPrefix.size());
    if (item.is_wildcard || name == item.item_name) names.push_back(name);
  }
  return names;
}

const UnitParamValue* FindUnitParamValue(std::string_view key) {
  const auto& declared = InstalledParams().declared;
  auto it = declared.find(std::string(key));
  return it == declared.end() ? nullptr : &it->second;
}

const UnitParamValue* FindUnitParamValueImported(const UnitParamImport& imp,
                                                 std::string_view name) {
  if (!imp.is_wildcard && imp.item_name != name) return nullptr;
  return FindUnitParamValue(UnitKey(imp.package_name, name));
}

static const UnitParamValue* FindUnitParamValueVisibleIn(
    std::string_view scope, std::string_view name) {
  if (const UnitParamValue* declared = FindUnitParamValue(UnitKey(scope, name)))
    return declared;
  const auto& imports = InstalledParams().imports;
  auto it = imports.find(std::string(scope));
  if (it == imports.end()) return nullptr;
  for (const UnitParamImport& imp : it->second) {
    if (const UnitParamValue* found = FindUnitParamValueImported(imp, name))
      return found;
  }
  return nullptr;
}

static bool DeclaredAfterTheJudgedConstant(const UnitParamValue& found) {
  return found.prefix == g_judged_scope && found.place >= g_judged_place;
}

const UnitParamValue* FindUnitParamValueOwn(std::string_view name) {
  for (std::string_view scope = g_unit_name_prefix; !scope.empty();) {
    const UnitParamValue* found = FindUnitParamValueVisibleIn(scope, name);
    if (found != nullptr && !DeclaredAfterTheJudgedConstant(*found)) {
      return found;
    }
    const std::size_t kOuter = scope.rfind('.');
    scope = kOuter == std::string_view::npos ? std::string_view{}
                                             : scope.substr(0, kOuter);
  }
  return nullptr;
}

const UnitParamValue* FindUnitParamValueInTheCompilationUnit(
    std::string_view name) {
  return FindUnitParamValueVisibleIn({}, name);
}

}  // namespace delta
