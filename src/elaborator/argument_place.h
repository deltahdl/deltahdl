#pragma once

#include <cstddef>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/unit_param_values.h"
#include "elaborator/value_scopes.h"

namespace delta {

struct ClassDecl;
struct CompilationUnit;
struct ModuleDecl;
struct ModuleItem;
struct RtlirModule;

using FunctionsByName = std::unordered_map<std::string_view, const ModuleItem*>;

struct ConstantsOfUnit {
  const CompilationUnit* unit = nullptr;
  const ScopeMap* constants = nullptr;
};

struct ConstantsOfDesign {
  std::vector<ConstantsOfUnit> units;
  const std::unordered_map<const ModuleDecl*, std::size_t>& unit_of_module;
  FunctionsByName package_functions;
};

struct ArgumentSurroundings {
  const RtlirModule* instance = nullptr;
  const CompilationUnit* unit = nullptr;
  ScopeMap constants = {};
  std::string_view package = {};
  GenBlockPrefixes blocks = {};
  std::unordered_set<std::string_view> locals = {};
  FunctionsByName functions = {};
  std::unordered_map<std::string_view, const ClassDecl*> classes = {};
};

class ArgumentPlace {
 public:
  explicit ArgumentPlace(const ArgumentSurroundings& around);

 private:
  ParamRangeRegistryGuard instance_;
  RegisteredGenScopeGuard blocks_;
  UnitNamePrefixGuard package_;
  ConstFuncUnitGuard unit_;
  ConstFuncRegistryGuard functions_;
  ParamClassRegistryGuard classes_;
  LocalNameFrame locals_;
};

ArgumentSurroundings SurroundingsOf(const NameScope& place,
                                    const RtlirModule* instance,
                                    const ValueScopes& scopes,
                                    const ConstantsOfDesign& design);

}  // namespace delta
