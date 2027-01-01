#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

bool AppendScopeSteps(const Expr* e, const ScopeMap& constants,
                      std::vector<ScopeStep>& steps) {
  if (e->kind == ExprKind::kMemberAccess) {
    if (!AppendScopeSteps(e->lhs, constants, steps)) return false;
    steps.push_back({.name = e->rhs->text, .indices = {}});
    return true;
  }
  if (e->kind == ExprKind::kSelect) {
    if (e->index_end != nullptr) return false;
    const std::optional<int64_t> kIndex = ConstEvalInt(e->index, constants);
    if (!kIndex || !AppendScopeSteps(e->base, constants, steps)) return false;
    steps.back().indices.push_back(*kIndex);
    return true;
  }
  if (e->kind != ExprKind::kIdentifier) return false;
  if (e->scope_prefix == "$root")
    steps.push_back({.name = e->scope_prefix, .indices = {}});
  steps.push_back({.name = e->text, .indices = {}});
  return true;
}

namespace {

const RtlirModule* ChildScope(const RtlirModule& mod, std::string_view name) {
  for (const RtlirModuleInst& child : mod.children) {
    if (child.inst_name == name) return child.resolved;
  }
  return nullptr;
}

DataType TypeSeenFromOutside(const DataType& written,
                             const DataType* resolved) {
  if (resolved != nullptr) return *resolved;
  if (written.kind != DataTypeKind::kNamed) return written;
  return DataType{};
}

ScopeMap InstanceConstants(const RtlirModule& mod,
                           const std::vector<std::string>& scopes,
                           const GenBlockConsts& consts,
                           const ScopeMap& unit_constants) {
  const GenBlockPrefixes kScopes(scopes.begin(), scopes.end());
  ScopeMap constants = unit_constants;
  BindModuleConstants(mod, kScopes, constants);
  for (const auto& [kName, kValue] : consts)
    BindDeclaredConstant(constants, kName, kValue);
  return constants;
}

const DataType* ResolvedTypeOf(const RtlirModule& mod, std::string_view name) {
  for (const RtlirVariable& var : mod.variables) {
    if (var.name == name) return var.dtype;
  }
  return nullptr;
}

std::optional<PatternTarget> ModuleItemTarget(const RtlirModule& mod,
                                              std::string_view name,
                                              const ScopeMap& unit_constants) {
  std::optional<PatternTarget> target = InstanceItemTarget(*mod.decl, name);
  if (!target) return std::nullopt;
  target->type = TypeSeenFromOutside(target->type, ResolvedTypeOf(mod, name));
  target->scope = InstanceConstants(mod, {}, {}, unit_constants);
  target->module = &mod;
  target->declared_name = name;
  return target;
}

std::vector<Expr*> WrittenDims(const std::vector<Expr*>* dims) {
  if (dims == nullptr) return {};
  return *dims;
}

template <typename Declared>
std::optional<PatternTarget> BlockItemTarget(
    const std::vector<Declared>& items, const RtlirModule& mod,
    const std::vector<std::string>& scopes, std::string_view name,
    const ScopeMap& unit_constants) {
  const std::string kScoped = scopes.back() + std::string(name);
  for (const Declared& item : items) {
    if (item.name != kScoped || item.gen_block_prefix != scopes.back())
      continue;
    PatternTarget target = ForeignTarget(
        TypeSeenFromOutside(*item.written_type, item.dtype),
        WrittenDims(item.declared_unpacked_dims),
        InstanceConstants(mod, scopes, item.gen_block_consts, unit_constants));
    target.module = &mod;
    target.declared_name = kScoped;
    return target;
  }
  return std::nullopt;
}

std::optional<PatternTarget> ElaboratedItemTarget(
    const RtlirModule& mod, const std::vector<std::string>& scopes,
    std::string_view name, const ScopeMap& unit_constants) {
  if (scopes.empty()) return ModuleItemTarget(mod, name, unit_constants);
  std::optional<PatternTarget> variable =
      BlockItemTarget(mod.variables, mod, scopes, name, unit_constants);
  if (variable) return variable;
  return BlockItemTarget(mod.nets, mod, scopes, name, unit_constants);
}

std::string StepName(const ScopeStep& step, std::string_view open,
                     std::string_view close) {
  std::string name(step.name);
  for (const int64_t kIndex : step.indices)
    name += std::format("{}{}{}", open, kIndex, close);
  return name;
}

bool DeclaresDirectly(const Stmt& block) {
  bool declares = false;
  ForEachChildStmt(&block, [&](const Stmt* sub) {
    if (sub != nullptr &&
        (sub->kind == StmtKind::kVarDecl || sub->decl_item != nullptr))
      declares = true;
  });
  return declares;
}

const Stmt* LabelledScope(const Stmt* s, std::string_view label) {
  if (s == nullptr) return nullptr;
  if (!s->label.empty()) return s->label == label ? s : nullptr;
  if ((s->kind == StmtKind::kBlock || s->kind == StmtKind::kFork) &&
      DeclaresDirectly(*s))
    return nullptr;
  const Stmt* found = nullptr;
  ForEachChildStmt(s, [&](const Stmt* sub) {
    if (found == nullptr) found = LabelledScope(sub, label);
  });
  return found;
}

std::vector<const Stmt*> ChildStmts(const Stmt& s) {
  std::vector<const Stmt*> stmts;
  ForEachChildStmt(&s, [&](const Stmt* sub) {
    if (sub != nullptr) stmts.push_back(sub);
  });
  return stmts;
}

struct BlockScope {
  std::vector<const Stmt*> stmts;
  bool automatic;
};

void BindBlockConstants(const std::vector<const Stmt*>& stmts,
                        ScopeMap& constants) {
  for (const Stmt* s : stmts) {
    if (s->kind != StmtKind::kVarDecl) continue;
    std::optional<int64_t> value;
    if (s->var_is_param && s->var_init != nullptr)
      value = FoldDeclaredParamValue(s->var_init, s->var_decl_type, constants);
    constants.erase(s->var_name);
    if (value) constants.emplace(s->var_name, *value);
  }
}

std::optional<PatternTarget> StaticVariableTarget(const BlockScope& scope,
                                                  std::string_view name,
                                                  ScopeMap constants) {
  for (const Stmt* s : scope.stmts) {
    if (s->kind != StmtKind::kVarDecl || s->var_is_param || s->var_name != name)
      continue;
    if (s->var_is_automatic || (scope.automatic && !s->var_is_static))
      return std::nullopt;
    return ForeignTarget(s->var_decl_type, s->var_unpacked_dims,
                         std::move(constants));
  }
  return std::nullopt;
}

std::optional<PatternTarget> BlockVariableTarget(
    const BlockScope& scope, std::span<const ScopeStep> steps,
    ScopeMap constants) {
  BindBlockConstants(scope.stmts, constants);
  if (!steps.front().indices.empty()) return std::nullopt;
  if (steps.size() == 1)
    return StaticVariableTarget(scope, steps.front().name,
                                std::move(constants));
  for (const Stmt* s : scope.stmts) {
    if (const Stmt* inner = LabelledScope(s, steps.front().name)) {
      return BlockVariableTarget(
          {.stmts = ChildStmts(*inner), .automatic = scope.automatic},
          steps.subspan(1), std::move(constants));
    }
  }
  return std::nullopt;
}

bool OwnedBy(const GenBlockPrefixes& prefixes, std::string_view prefix) {
  return prefix.empty() ? prefixes.empty()
                        : !prefixes.empty() && prefixes.back() == prefix;
}

std::optional<PatternTarget> SubroutineVariableTarget(
    const ModuleItem& sub, std::span<const ScopeStep> steps,
    ScopeMap constants) {
  if (sub.is_automatic) return std::nullopt;
  if (steps.size() == 1) {
    for (const FunctionArg& arg : sub.func_args) {
      if (arg.name == steps.front().name)
        return ForeignTarget(arg.data_type, arg.unpacked_dims,
                             std::move(constants));
    }
  }
  const std::vector<const Stmt*> kStmts(sub.func_body_stmts.begin(),
                                        sub.func_body_stmts.end());
  return BlockVariableTarget({.stmts = kStmts, .automatic = false}, steps,
                             std::move(constants));
}

const ModuleItem* ModuleSubroutineNamed(const ModuleDecl& decl,
                                        std::string_view name) {
  for (const ModuleItem* item : decl.items) {
    if ((item->kind == ModuleItemKind::kFunctionDecl ||
         item->kind == ModuleItemKind::kTaskDecl) &&
        item->method_class.empty() && item->name == name)
      return item;
  }
  return nullptr;
}

const RtlirGenBlockSubroutine* GenBlockSubroutineNamed(const RtlirModule& mod,
                                                       std::string_view prefix,
                                                       std::string_view name) {
  for (const RtlirGenBlockSubroutine& sub : mod.gen_block_subroutines) {
    if (OwnedBy(sub.gen_block_prefixes, prefix) && sub.decl->name == name)
      return &sub;
  }
  return nullptr;
}

std::optional<PatternTarget> ScopeBlockTarget(
    const RtlirModule& mod, const std::vector<std::string>& scopes,
    std::span<const ScopeStep> steps, const ScopeMap& unit_constants) {
  const std::string_view kPrefix =
      scopes.empty() ? std::string_view{} : std::string_view(scopes.back());
  const std::string_view kName = steps.front().name;
  if (!steps.front().indices.empty()) return std::nullopt;
  for (const RtlirProcess& process : mod.processes) {
    if (!OwnedBy(process.gen_block_prefixes, kPrefix)) continue;
    if (const Stmt* block = LabelledScope(process.body, kName)) {
      return BlockVariableTarget(
          {.stmts = ChildStmts(*block), .automatic = mod.decl->is_automatic},
          steps.subspan(1),
          InstanceConstants(mod, scopes, process.gen_block_consts,
                            unit_constants));
    }
  }
  const ModuleItem* own =
      kPrefix.empty() ? ModuleSubroutineNamed(*mod.decl, kName) : nullptr;
  if (own != nullptr) {
    return SubroutineVariableTarget(
        *own, steps.subspan(1),
        InstanceConstants(mod, scopes, {}, unit_constants));
  }
  const RtlirGenBlockSubroutine* sub =
      GenBlockSubroutineNamed(mod, kPrefix, kName);
  if (sub == nullptr) return std::nullopt;
  return SubroutineVariableTarget(
      *sub->decl, steps.subspan(1),
      InstanceConstants(mod, scopes, sub->gen_block_consts, unit_constants));
}

std::optional<PatternTarget> ElaboratedPathTarget(
    const RtlirModule* mod, std::vector<std::string> scopes,
    std::span<const ScopeStep> steps, const ScopeMap& unit_constants) {
  for (size_t i = 0; i + 1 < steps.size(); ++i) {
    const ScopeStep& step = steps[i];
    const std::string kPrefix = scopes.empty() ? "" : scopes.back();
    if (const RtlirModule* child =
            ChildScope(*mod, kPrefix + StepName(step, "[", "]"))) {
      mod = child;
      scopes.clear();
      continue;
    }
    if (std::optional<PatternTarget> inside =
            ScopeBlockTarget(*mod, scopes, steps.subspan(i), unit_constants))
      return inside;
    scopes.push_back(kPrefix + StepName(step, "_", "") + "_");
  }
  return ElaboratedItemTarget(*mod, scopes, steps.back().name, unit_constants);
}

std::optional<PatternTarget> ResolveDownward(const RtlirModule& mod,
                                             const GenBlockPrefixes& scopes,
                                             std::span<const ScopeStep> steps,
                                             const ScopeMap& unit_constants) {
  for (size_t depth = scopes.size(); depth > 0; --depth) {
    const std::vector<std::string> kScopes(
        scopes.begin(), scopes.begin() + static_cast<std::ptrdiff_t>(depth));
    std::optional<PatternTarget> target =
        ElaboratedPathTarget(&mod, kScopes, steps, unit_constants);
    if (target) return target;
  }
  return ElaboratedPathTarget(&mod, {}, steps, unit_constants);
}

bool IsInterfacePort(const ModuleDecl& decl, std::string_view name) {
  return std::ranges::any_of(decl.ports, [&](const PortDecl& port) {
    return port.is_interface_port && port.name == name;
  });
}

const RtlirModule* TopNamed(const std::vector<RtlirModule*>& tops,
                            std::string_view name) {
  for (const RtlirModule* top : tops) {
    if (top->decl->name == name) return top;
  }
  return nullptr;
}

std::vector<InstArrayDim> ArrayDimsNamed(const RtlirModule& mod,
                                         std::string_view name) {
  for (const RtlirModuleInst& child : mod.children) {
    if (child.array.path == name) return child.array.dims;
  }
  for (const RtlirPort& port : mod.ports) {
    if (!port.Declares(name)) continue;
    std::vector<InstArrayDim> dims;
    dims.reserve(port.unpacked_dims.size());
    for (const RtlirUnpackedDim& dim : port.unpacked_dims)
      dims.push_back({.left = dim.left, .right = dim.right});
    return dims;
  }
  return {};
}

void SelectConnectedElements(const RtlirModule& mod, const ScopeStep& port,
                             const RtlirModule& owner, ScopeStep& connected) {
  const std::vector<InstArrayDim> kPort = ArrayDimsNamed(mod, port.name);
  const std::vector<InstArrayDim> kConnected =
      ArrayDimsNamed(owner, connected.name);
  const size_t kTaken = std::min(connected.indices.size(), kConnected.size());
  const size_t kCount =
      std::min({port.indices.size(), kPort.size(), kConnected.size() - kTaken});
  for (size_t k = 0; k < kCount; ++k) {
    connected.indices.push_back(kConnected[kTaken + k].IndexFromLeft(
        kPort[k].FromLeft(port.indices[k])));
  }
}

std::optional<PatternTarget> ThroughInterfacePort(
    std::span<const ScopeStep> steps, const TreeSite& site,
    const ScopeMap& unit_constants) {
  if (site.ancestors.empty()) return std::nullopt;
  const TreeFrame& parent = site.ancestors.back();
  for (const RtlirPortBinding& binding : parent.below->port_bindings) {
    if (binding.port_name != steps.front().name ||
        binding.connection == nullptr)
      continue;
    ScopeMap constants = unit_constants;
    BindModuleConstants(*parent.mod, parent.below->gen_block_prefixes,
                        constants);
    for (const auto& [kName, kValue] : parent.below->gen_block_consts)
      BindDeclaredConstant(constants, kName, kValue);
    std::vector<ScopeStep> through;
    if (!AppendScopeSteps(binding.connection, constants, through))
      return std::nullopt;
    SelectConnectedElements(site.mod, steps.front(), *parent.mod,
                            through.back());
    through.insert(through.end(), steps.begin() + 1, steps.end());
    return ResolveSteps(
        through,
        {.mod = *parent.mod,
         .scopes = parent.below->gen_block_prefixes,
         .ancestors = site.ancestors.first(site.ancestors.size() - 1),
         .tops = site.tops},
        unit_constants);
  }
  return std::nullopt;
}

std::optional<PatternTarget> ResolveUpward(std::span<const ScopeStep> steps,
                                           const TreeSite& site,
                                           const ScopeMap& unit_constants) {
  const bool kNamesAScope = steps.front().indices.empty();
  for (auto frame = site.ancestors.rbegin(); frame != site.ancestors.rend();
       ++frame) {
    std::optional<PatternTarget> target = ResolveDownward(
        *frame->mod, frame->below->gen_block_prefixes, steps, unit_constants);
    if (target) return target;
    if (kNamesAScope && frame->mod->decl->name == steps.front().name)
      return ElaboratedPathTarget(frame->mod, {}, steps.subspan(1),
                                  unit_constants);
  }
  if (!kNamesAScope) return std::nullopt;
  if (const RtlirModule* top = TopNamed(site.tops, steps.front().name))
    return ElaboratedPathTarget(top, {}, steps.subspan(1), unit_constants);
  if (steps.front().name != "$root" || steps.size() < 3) return std::nullopt;
  const RtlirModule* root = TopNamed(site.tops, steps[1].name);
  if (root == nullptr) return std::nullopt;
  return ElaboratedPathTarget(root, {}, steps.subspan(2), unit_constants);
}

}  // namespace

std::optional<PatternTarget> ResolveSteps(std::span<const ScopeStep> steps,
                                          const TreeSite& site,
                                          const ScopeMap& unit_constants) {
  const ScopeStep& first = steps.front();
  if (IsInterfacePort(*site.mod.decl, first.name))
    return ThroughInterfacePort(steps, site, unit_constants);
  if (first.indices.empty() && first.name == site.mod.decl->name)
    return ElaboratedPathTarget(&site.mod, {}, steps.subspan(1),
                                unit_constants);
  std::optional<PatternTarget> target =
      ResolveDownward(site.mod, site.scopes, steps, unit_constants);
  if (target) return target;
  return ResolveUpward(steps, site, unit_constants);
}

bool NamesVariableOf(const RtlirModule& mod, const GenBlockPrefixes& scopes,
                     std::string_view name) {
  const auto kDeclares = [&](std::string_view declared) {
    if (declared == name) return true;
    return std::ranges::any_of(scopes, [&](std::string_view prefix) {
      return declared.size() == prefix.size() + name.size() &&
             declared.starts_with(prefix) && declared.ends_with(name);
    });
  };
  return std::ranges::any_of(
             mod.variables,
             [&](const RtlirVariable& var) { return kDeclares(var.name); }) ||
         std::ranges::any_of(mod.nets, [&](const RtlirNet& net) {
           return kDeclares(net.name);
         });
}

}  // namespace delta
