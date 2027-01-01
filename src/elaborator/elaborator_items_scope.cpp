#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/dollar_contexts.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_validate_operations.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/specparam_values.h"
#include "elaborator/type_eval.h"
#include "elaborator/unit_scope_order.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

ScopeMap ElaboratorOperationRules::BuildParamScope(
    const RtlirModule* mod) const {
  return BuildParamScope(mod, gen_prefix_scopes_);
}

ScopeMap ElaboratorOperationRules::BuildParamScope(
    const RtlirModule* mod, const std::vector<std::string_view>& scopes) const {
  ScopeMap scope = UnitParamScope();
  BindModuleConstants(*mod, scopes, scope);
  return scope;
}

ScopeMap Elaborator::BuildConstantScope(RtlirModule* mod) const {
  return BuildConstantScope(mod, gen_prefix_scopes_);
}

ScopeMap Elaborator::BuildConstantScope(RtlirModule* mod,
                                        const GenBlockPrefixes& scopes) const {
  if (mod->specparams.empty()) return BuildParamScope(mod, scopes);
  ResolveSpecparams(*mod, BuildParamScope(mod, {}), typedefs_);
  ScopeMap scope = UnitParamScope();
  for (const RtlirParamDecl& specparam : mod->specparams) {
    if (!specparam.is_resolved) continue;
    BindDeclaredConstant(scope, specparam.name, specparam.resolved_value);
  }
  BindModuleConstants(*mod, scopes, scope);
  return scope;
}

ScopeMap ElaboratorOperationRules::UnitParamScope() const {
  return cu_param_scope_;
}

ScopeMap ElaboratorOperationRules::InstantiatingScope() const {
  const RtlirModule* instantiating = RegisteredModule();
  return instantiating == nullptr ? UnitParamScope()
                                  : BuildParamScope(instantiating);
}

static void BindImportedName(const RtlirImportedName& imported,
                             ScopeMap& scope) {
  if (imported.value) {
    scope[imported.name] = *imported.value;
  } else {
    scope.erase(imported.name);
  }
  SetTwoStateReading(scope, imported.name, imported.two_state_reading);
}

static void BindConstantsDeclaredIn(const RtlirModule& mod,
                                    std::string_view block, ScopeMap& scope) {
  const auto kIndex = mod.loop_indices.find(block);
  if (kIndex != mod.loop_indices.end())
    BindDeclaredConstant(scope, kIndex->second.name, kIndex->second.value);
  for (const RtlirEnumMember& constant : mod.enum_constants) {
    if (constant.gen_block_prefix == block)
      BindDeclaredConstant(scope, constant.name, constant.value);
  }
  for (const RtlirParamDecl& param : mod.params) {
    if (param.is_resolved && param.gen_block_prefix == block)
      BindDeclaredConstant(scope, param.name, param.resolved_value);
  }
  for (const RtlirImportedName& imported : mod.block_imported_names) {
    if (imported.gen_block_prefix == block) BindImportedName(imported, scope);
  }
}

static void BindImportedEnumConstants(const RtlirModule& mod, ScopeMap& scope) {
  for (const auto& entry : mod.enum_types) {
    for (const RtlirEnumMember& constant : entry.second) {
      if (!constant.is_hidden && constant.gen_block_prefix.empty())
        BindDeclaredConstant(scope, constant.name, constant.value);
    }
  }
}

void BindModuleConstants(const RtlirModule& mod, const GenBlockPrefixes& scopes,
                         ScopeMap& scope) {
  BindImportedEnumConstants(mod, scope);
  for (const auto& [kName, kValue] : mod.constant_formals)
    BindDeclaredConstant(scope, kName, kValue);
  BindConstantsDeclaredIn(mod, {}, scope);
  for (std::string_view block : scopes)
    BindConstantsDeclaredIn(mod, block, scope);
}

bool Elaborator::RefersToUnboundedParam(const RtlirModule* mod,
                                        std::string_view name) const {
  const RtlirParamDecl* param = NearestParam(name, *mod, gen_prefix_scopes_);
  return param != nullptr && param->is_unbounded;
}

Expr* Elaborator::DollarPassedBy(const Expr* value, const RtlirModule* mod) {
  if (value == nullptr || value->kind != ExprKind::kIdentifier ||
      !value->scope_prefix.empty() ||
      !RefersToUnboundedParam(mod, value->text)) {
    return nullptr;
  }
  auto* dollar = arena_.Create<Expr>(*value);
  dollar->text = "$";
  return dollar;
}

void Elaborator::PassDollarArguments(ParamList& child_params,
                                     const RtlirModule* mod) {
  for (ParamOverride& ovr : child_params) {
    Expr* dollar = ovr.unfolded ? DollarPassedBy(ovr.value_expr, mod) : nullptr;
    if (dollar == nullptr) continue;
    ovr.value_expr = dollar;
    ovr.unfolded = false;
  }
}

bool Elaborator::ContainsDollarSubexpr(const Expr* e) const {
  return ContainsDollar(e);
}

bool Elaborator::DeclaresNetOrVariable(std::string_view name) const {
  return var_types_.count(name) != 0 || net_names_.count(name) != 0;
}

bool Elaborator::NamesNet(std::string_view name, SourceLoc loc) const {
  if (net_names_.count(name) != 0) return true;
  if (var_types_.count(name) != 0) return false;
  for (const ModuleDecl* decl : module_decl_path_) {
    if (ModuleDeclaresName(decl, name)) return false;
  }
  return UnitNetBefore(unit_, name, loc) != nullptr;
}

bool Elaborator::RootNamesNet(std::string_view root, SourceLoc loc) const {
  constexpr std::string_view kUnitPrefix = "$unit::";
  if (!root.starts_with(kUnitPrefix)) return NamesNet(root, loc);
  return UnitNetBefore(unit_, root.substr(kUnitPrefix.size()), loc) != nullptr;
}

std::unordered_set<std::string_view> Elaborator::NetNamesAt(
    SourceLoc loc) const {
  std::unordered_set<std::string_view> names = net_names_;
  for (const ModuleItem* item : unit_->cu_items) {
    if (NamesNet(item->name, loc)) names.insert(item->name);
  }
  return names;
}

std::string_view Elaborator::ScopedName(std::string_view base) {
  if (gen_prefix_.empty()) return base;
  std::string full = gen_prefix_ + std::string(base);
  return {arena_.AllocString(full.c_str(), full.size()), full.size()};
}

std::string_view Elaborator::InternedGenPrefix() {
  if (gen_prefix_.empty()) return {};
  return {arena_.AllocString(gen_prefix_.c_str(), gen_prefix_.size()),
          gen_prefix_.size()};
}

}  // namespace delta
