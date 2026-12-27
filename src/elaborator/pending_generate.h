#pragma once

#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/property_rewrite.h"
#include "elaborator/type_eval.h"

namespace delta {

struct CompilationUnit;
struct Expr;
struct ModuleDecl;
struct ModuleItem;
struct RtlirModule;

struct PendingGenerate {
  ModuleItem* item;
  RtlirModule* mod;
  TypedefMap typedefs;
  ScopeMap cu_param_scope;
  std::unordered_map<std::string_view, const ModuleItem*> func_decls;
  PropertyRegistry property_registry;
  std::string config_inst_path;
  std::string library;
  std::unordered_map<std::string_view, std::string_view> interface_inst_types;
  std::unordered_set<std::string_view> interfaces_below;
  std::vector<const ModuleDecl*> module_decl_path;
  std::vector<const RtlirModule*> module_path;
  std::vector<std::vector<const void*>> instantiating_bodies;
  std::unordered_map<std::string_view, std::vector<Expr*>> td_array_dims;
  std::vector<std::unordered_map<std::string_view, std::string_view>>
      generic_port_interfaces;
  std::unordered_map<std::string_view, ModuleDecl*> nested_module_decls;
  std::unordered_map<std::string_view, ModuleDecl*> enclosing_nested_decls;
  std::vector<std::unordered_set<std::string_view>> enclosing_scope_names;
  const CompilationUnit* unit;
};

std::vector<PendingGenerate> TakePendingBatch(
    std::vector<PendingGenerate>& pending);

}  // namespace delta
