#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/design_name_lookup.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

PatternTarget DeclaredTarget(const DataType& type,
                             const std::vector<Expr*>& dims) {
  return PatternTarget{.type = type,
                       .dims = dims,
                       .scope = std::nullopt,
                       .first_size = std::nullopt};
}

PatternTarget ForeignTarget(const DataType& type,
                            const std::vector<Expr*>& dims, ScopeMap scope) {
  return PatternTarget{.type = type,
                       .dims = dims,
                       .scope = std::move(scope),
                       .first_size = std::nullopt};
}

struct OwnType {
  const ClassMember* member;
  const ClassDecl* owner;
};

OwnType OwnTypeNamed(const ClassDecl* home, std::string_view name,
                     const CompilationUnit* unit) {
  for (const ClassDecl* c = home; c != nullptr; c = FindBaseClass(c, unit)) {
    for (const ClassMember* m : c->members) {
      if ((m->kind == ClassMemberKind::kTypedef ||
           m->kind == ClassMemberKind::kClassDecl) &&
          m->name == name)
        return {.member = m, .owner = c};
    }
  }
  return {.member = nullptr, .owner = nullptr};
}

PatternTarget OwnTypedefTarget(PatternTarget target, const ClassDecl* home,
                               const CompilationUnit* unit) {
  if (home == nullptr || target.type.kind != DataTypeKind::kNamed ||
      !target.type.scope_name.empty())
    return target;
  const OwnType kOwn = OwnTypeNamed(home, target.type.type_name, unit);
  if (kOwn.member == nullptr) return target;
  if (kOwn.member->kind == ClassMemberKind::kClassDecl) {
    target.type.scope_name = kOwn.owner->name;
    return target;
  }
  const ModuleItem& kTypedef = *kOwn.member->typedef_item;
  target.type = kTypedef.typedef_type;
  target.dims.insert(target.dims.end(), kTypedef.unpacked_dims.begin(),
                     kTypedef.unpacked_dims.end());
  return target;
}

bool DeclaresVariable(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kVarDecl ||
         item.kind == ModuleItemKind::kNetDecl;
}

const ModuleItem* DeclaredItem(const std::vector<ModuleItem*>& items,
                               std::string_view name) {
  for (const ModuleItem* item : items) {
    if (DeclaresVariable(*item) && item->name == name) return item;
  }
  return nullptr;
}

std::optional<PatternTarget> InstanceItemTarget(const ModuleDecl& decl,
                                                std::string_view name) {
  for (const PortDecl& port : decl.ports) {
    if (port.name == name)
      return ForeignTarget(port.data_type, port.unpacked_dims, ScopeMap{});
  }
  const ModuleItem* item = DeclaredItem(decl.items, name);
  if (item == nullptr) return std::nullopt;
  return ForeignTarget(item->data_type, item->unpacked_dims, ScopeMap{});
}

const Expr* WrittenActual(const std::vector<DataType>& actuals,
                          std::string_view name, size_t index) {
  for (const DataType& actual : actuals) {
    if (actual.param_arg_name == name) return actual.type_ref_expr;
  }
  if (index < actuals.size() && actuals[index].param_arg_name.empty())
    return actuals[index].type_ref_expr;
  return nullptr;
}

struct ParamHeader {
  const std::vector<std::pair<std::string_view, Expr*>>& params;
  const std::vector<DataType>& types;
  const std::unordered_set<std::string_view>& fixed;
};

struct Specialization {
  const std::vector<DataType>* actuals;
  const ScopeMap& actual_scope;
};

ScopeMap SpecializedConstants(const ParamHeader& header,
                              const Specialization& spec, ScopeMap constants) {
  for (size_t i = 0; i < header.params.size(); ++i) {
    const auto& [kName, kDefault] = header.params[i];
    const Expr* actual = spec.actuals == nullptr
                             ? nullptr
                             : WrittenActual(*spec.actuals, kName, i);
    std::optional<int64_t> value;
    if (actual != nullptr) {
      value =
          FoldDeclaredParamValue(actual, header.types[i], spec.actual_scope);
    } else if (kDefault != nullptr &&
               (spec.actuals != nullptr || header.fixed.contains(kName))) {
      value = FoldDeclaredParamValue(kDefault, header.types[i], constants);
    }
    constants.erase(kName);
    if (value) constants.emplace(kName, *value);
  }
  return constants;
}

ScopeMap ClassConstants(const ClassDecl& cls, const Specialization& spec,
                        const ScopeMap& outer, const CompilationUnit* unit,
                        std::vector<const ClassDecl*>& chain) {
  chain.push_back(&cls);
  const ScopeMap kOwn =
      SpecializedConstants({.params = cls.params,
                            .types = cls.param_types,
                            .fixed = cls.localparam_port_names},
                           spec, outer);
  ScopeMap constants = outer;
  const ClassDecl* base = FindBaseClass(&cls, unit);
  if (base != nullptr && std::ranges::find(chain, base) == chain.end()) {
    constants = ClassConstants(
        *base, {.actuals = &cls.base_class_type_params, .actual_scope = kOwn},
        outer, unit, chain);
  }
  for (const auto& [kName, kDefault] : cls.params) {
    constants.erase(kName);
    auto own = kOwn.find(kName);
    if (own != kOwn.end()) constants.emplace(kName, own->second);
  }
  for (const ClassMember* m : cls.members) {
    if (m->kind != ClassMemberKind::kProperty) continue;
    std::optional<int64_t> value;
    if (m->is_param && m->init_expr != nullptr)
      value = FoldDeclaredParamValue(m->init_expr, m->data_type, constants);
    constants.erase(m->name);
    if (value) constants.emplace(m->name, *value);
  }
  return constants;
}

ScopeMap ClassConstants(const ClassDecl& cls, const Specialization& spec,
                        const ScopeMap& outer, const CompilationUnit* unit) {
  std::vector<const ClassDecl*> chain;
  return ClassConstants(cls, spec, outer, unit, chain);
}

const ClassDecl* ClassNamed(std::string_view name,
                            const PatternTargetScope& scope) {
  if (scope.module != nullptr) {
    if (const ClassDecl* own = ClassAtSite(
            name, {.items = scope.module->items, .classes = nullptr}))
      return own;
  }
  return FindClassDecl(name, scope.unit);
}

ScopeMap ClassOuterConstants(const ClassDecl& cls,
                             const PatternTargetScope& scope) {
  for (const PackageDecl* pkg : scope.unit->packages) {
    if (ClassAtSite(cls.name, {.items = pkg->items, .classes = nullptr}) ==
        &cls)
      return PackageConstants(scope.unit_constants, *pkg);
  }
  if (scope.module != nullptr &&
      ClassAtSite(cls.name,
                  {.items = scope.module->items, .classes = nullptr}) == &cls)
    return scope.constants;
  return scope.unit_constants;
}

std::optional<PatternTarget> PropertyTarget(const ClassDecl* cls,
                                            std::string_view name,
                                            const Specialization& spec,
                                            const PatternTargetScope& scope) {
  std::vector<const ClassDecl*> chain;
  for (const ClassDecl* c = cls;
       c != nullptr && std::ranges::find(chain, c) == chain.end();
       c = FindBaseClass(c, scope.unit)) {
    chain.push_back(c);
    for (const ClassMember* m : c->members) {
      if (m->kind == ClassMemberKind::kProperty && !m->is_param &&
          m->name == name)
        return OwnTypedefTarget(
            ForeignTarget(
                m->data_type, m->unpacked_dims,
                ClassConstants(*cls, spec, ClassOuterConstants(*cls, scope),
                               scope.unit)),
            c, scope.unit);
    }
  }
  return std::nullopt;
}

std::optional<PatternTarget> InterfaceTarget(const DataType& type,
                                             std::string_view name,
                                             const PatternTargetScope& scope) {
  const ModuleDecl* ifc = FindDefinition(scope.unit, type.type_name);
  if (ifc == nullptr) return std::nullopt;
  std::optional<PatternTarget> target = InstanceItemTarget(*ifc, name);
  if (!target) return std::nullopt;
  static const std::unordered_set<std::string_view> kNoFixed;
  target->scope = SpecializedConstants(
      {.params = ifc->params, .types = ifc->param_types, .fixed = kNoFixed},
      {.actuals = &type.type_params, .actual_scope = scope.constants},
      scope.unit_constants);
  return target;
}

std::optional<PatternTarget> TypedTarget(
    const DataType& type, std::string_view name,
    const PatternTargetScope& scope,
    const std::optional<ScopeMap>& member_scope) {
  if (type.kind == DataTypeKind::kVirtualInterface)
    return InterfaceTarget(type, name, scope);
  const ClassDecl* cls = type.scope_name.empty()
                             ? ClassNamed(type.type_name, scope)
                             : ClassOfDeclaredType(type, {}, scope.unit);
  if (cls != nullptr) {
    return PropertyTarget(
        cls, name,
        {.actuals = &type.type_params, .actual_scope = scope.constants}, scope);
  }
  const std::vector<StructMember>* members =
      StructMembersOf(type, scope.typedefs);
  if (members == nullptr) return std::nullopt;
  for (const StructMember& m : *members) {
    if (m.name == name)
      return PatternTarget{.type = MemberWrittenType(m),
                           .dims = m.unpacked_dims,
                           .scope = member_scope,
                           .first_size = std::nullopt};
  }
  return std::nullopt;
}

std::optional<PatternTarget> ScopedTarget(std::string_view prefix,
                                          std::string_view name,
                                          const PatternTargetScope& scope) {
  const PackageDecl* pkg = scope.class_names.contains(prefix)
                               ? nullptr
                               : FindPackage(scope.unit, prefix);
  if (pkg == nullptr) {
    return PropertyTarget(ClassNamed(prefix, scope), name,
                          {.actuals = nullptr, .actual_scope = scope.constants},
                          scope);
  }
  const ModuleItem* item = DeclaredItem(pkg->items, name);
  if (item == nullptr) return std::nullopt;
  return ForeignTarget(item->data_type, item->unpacked_dims,
                       PackageConstants(scope.unit_constants, *pkg));
}

struct ScopeStep {
  std::string_view name;
  std::vector<int64_t> indices;
};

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
  steps.push_back({.name = e->text, .indices = {}});
  return true;
}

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

std::optional<PatternTarget> ElaboratedItemTarget(
    const RtlirModule& mod, const std::vector<std::string>& scopes,
    std::string_view name, const ScopeMap& unit_constants) {
  if (scopes.empty()) {
    std::optional<PatternTarget> target = InstanceItemTarget(*mod.decl, name);
    if (!target) return std::nullopt;
    target->type = TypeSeenFromOutside(target->type, ResolvedTypeOf(mod, name));
    target->scope = InstanceConstants(mod, scopes, {}, unit_constants);
    return target;
  }
  const std::string kScoped = scopes.back() + std::string(name);
  for (const RtlirVariable& var : mod.variables) {
    if (var.name != kScoped || var.written_type == nullptr ||
        var.declared_unpacked_dims == nullptr)
      continue;
    return ForeignTarget(
        TypeSeenFromOutside(*var.written_type, var.dtype),
        *var.declared_unpacked_dims,
        InstanceConstants(mod, scopes, var.gen_block_consts, unit_constants));
  }
  return std::nullopt;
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
    const ModuleItem& sub, const RtlirModule& mod,
    std::span<const ScopeStep> steps, ScopeMap constants) {
  if (sub.is_automatic || (mod.decl->is_automatic && !sub.is_static))
    return std::nullopt;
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
        *own, mod, steps.subspan(1),
        InstanceConstants(mod, scopes, {}, unit_constants));
  }
  const RtlirGenBlockSubroutine* sub =
      GenBlockSubroutineNamed(mod, kPrefix, kName);
  if (sub == nullptr) return std::nullopt;
  return SubroutineVariableTarget(
      *sub->decl, mod, steps.subspan(1),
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
  if (!steps.back().indices.empty()) return std::nullopt;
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

std::optional<PatternTarget> ResolveSteps(std::span<const ScopeStep> steps,
                                          const TreeSite& site,
                                          const ScopeMap& unit_constants);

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

std::optional<PatternTarget> ResolveSteps(std::span<const ScopeStep> steps,
                                          const TreeSite& site,
                                          const ScopeMap& unit_constants) {
  const ScopeStep& first = steps.front();
  if (first.indices.empty() && IsInterfacePort(*site.mod.decl, first.name))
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

std::optional<PatternTarget> MemberOfTarget(
    const std::optional<PatternTarget>& outer, std::string_view name,
    const PatternTargetScope& scope) {
  if (!outer) return std::nullopt;
  const PatternTargetScope kSeen{
      .decls = scope.decls,
      .constants = outer->scope ? *outer->scope : scope.constants,
      .module = scope.module,
      .tree = scope.tree,
      .cls = scope.cls,
      .unit = scope.unit,
      .typedefs = scope.typedefs,
      .class_names = scope.class_names,
      .unit_constants = scope.unit_constants};
  return TypedTarget(outer->type, name, kSeen, outer->scope);
}

std::optional<PatternTarget> SelectedElements(
    std::optional<PatternTarget> target, size_t selects) {
  if (target) {
    const size_t kTaken = std::min(selects, target->dims.size());
    target->dims.erase(
        target->dims.begin(),
        target->dims.begin() + static_cast<std::ptrdiff_t>(kTaken));
  }
  return target;
}

std::optional<PatternTarget> PrefixTarget(std::span<const ScopeStep> steps,
                                          const PatternTargetScope& scope) {
  std::vector<ScopeStep> named(steps.begin(), steps.end());
  const size_t kSelects = named.back().indices.size();
  named.back().indices.clear();
  return SelectedElements(
      ResolveSteps(named, *scope.tree, scope.unit_constants), kSelects);
}

std::optional<PatternTarget> MemberSteps(std::optional<PatternTarget> target,
                                         std::span<const ScopeStep> steps,
                                         const PatternTargetScope& scope) {
  for (const ScopeStep& step : steps)
    target = SelectedElements(MemberOfTarget(target, step.name, scope),
                              step.indices.size());
  return target;
}

std::optional<PatternTarget> TreeTarget(const Expr* access,
                                        const PatternTargetScope& scope) {
  const Expr* root = access;
  while (root->kind == ExprKind::kMemberAccess ||
         root->kind == ExprKind::kSelect) {
    if (root->is_scope_resolution) return std::nullopt;
    root = root->kind == ExprKind::kSelect ? root->base : root->lhs;
  }
  if (root->text == "this" || root->text == "super" ||
      scope.decls.Find(root->text) != nullptr ||
      NamesVariableOf(scope.tree->mod, scope.tree->scopes, root->text))
    return std::nullopt;
  std::vector<ScopeStep> steps;
  if (root->scope_prefix == "$root")
    steps.push_back({.name = root->scope_prefix, .indices = {}});
  if (!AppendScopeSteps(access, scope.constants, steps)) return std::nullopt;
  const std::span<const ScopeStep> kSteps(steps);
  for (size_t kept = steps.size(); kept > 1; --kept) {
    std::optional<PatternTarget> target =
        PrefixTarget(kSteps.first(kept), scope);
    if (target)
      return MemberSteps(std::move(target), kSteps.subspan(kept), scope);
  }
  return std::nullopt;
}

std::optional<PatternTarget> SelfPropertyTarget(
    std::string_view self, std::string_view name,
    const PatternTargetScope& scope) {
  if (self == "this" || scope.cls == nullptr)
    return PropertyTarget(scope.cls, name,
                          {.actuals = nullptr, .actual_scope = scope.constants},
                          scope);
  return PropertyTarget(FindBaseClass(scope.cls, scope.unit), name,
                        {.actuals = &scope.cls->base_class_type_params,
                         .actual_scope = scope.constants},
                        scope);
}

std::optional<PatternTarget> MemberTarget(
    const Expr* access, const PatternTargetScope& scope,
    const std::unordered_map<std::string_view, std::vector<Expr*>>&
        td_array_dims) {
  const Expr* base = access->lhs;
  if (scope.tree != nullptr) return TreeTarget(access, scope);
  const std::string_view kName = access->rhs->text;
  if (base->kind == ExprKind::kIdentifier && access->is_scope_resolution)
    return ScopedTarget(base->text, kName, scope);
  if (base->kind == ExprKind::kIdentifier &&
      (base->text == "this" || base->text == "super"))
    return SelfPropertyTarget(base->text, kName, scope);
  return MemberOfTarget(PatternTargetOf(base, scope, td_array_dims), kName,
                        scope);
}

std::optional<PatternTarget> RootTarget(
    const Expr* root, const PatternTargetScope& scope,
    const std::unordered_map<std::string_view, std::vector<Expr*>>&
        td_array_dims) {
  if (root->kind == ExprKind::kMemberAccess)
    return MemberTarget(root, scope, td_array_dims);
  if (root->kind != ExprKind::kIdentifier || scope.tree != nullptr)
    return std::nullopt;
  if (const BodyDeclScopes::Decl* decl = scope.decls.Find(root->text))
    return OwnTypedefTarget(DeclaredTarget(*decl->type, *decl->unpacked_dims),
                            scope.cls, scope.unit);
  if (scope.module == nullptr) return std::nullopt;
  for (const PortDecl& port : scope.module->ports) {
    if (port.name == root->text)
      return DeclaredTarget(port.data_type, port.unpacked_dims);
  }
  return std::nullopt;
}

std::optional<int64_t> SliceWidth(const Expr* sel, const ScopeMap& constants) {
  if (sel->is_part_select_plus || sel->is_part_select_minus)
    return ConstEvalInt(sel->index_end, constants);
  const std::optional<int64_t> kLeft = ConstEvalInt(sel->index, constants);
  const std::optional<int64_t> kRight = ConstEvalInt(sel->index_end, constants);
  if (!kLeft || !kRight) return std::nullopt;
  return std::abs(*kLeft - *kRight) + 1;
}

void DeclareProperties(const ClassDecl& cls, const CompilationUnit* unit,
                       BodyDeclScopes& decls) {
  std::vector<const ClassDecl*> chain;
  for (const ClassDecl* c = &cls;
       c != nullptr && std::ranges::find(chain, c) == chain.end();
       c = FindBaseClass(c, unit))
    chain.push_back(c);
  for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
    for (const ClassMember* m : (*it)->members) {
      if (m->kind == ClassMemberKind::kProperty && !m->is_param)
        decls.DeclareVar(m->name, &m->data_type, &m->unpacked_dims);
    }
  }
}

}  // namespace

ClassBodyPlace OpenClassBody(const ClassDecl& cls, const BodyDeclScopes& outer,
                             const ScopeMap& constants,
                             const CompilationUnit* unit) {
  ClassBodyPlace body{.decls = outer,
                      .constants = ClassConstants(
                          cls, {.actuals = nullptr, .actual_scope = constants},
                          constants, unit)};
  DeclareProperties(cls, unit, body.decls);
  return body;
}

std::optional<PatternTarget> PatternTargetOf(
    const Expr* lhs, const PatternTargetScope& scope,
    const std::unordered_map<std::string_view, std::vector<Expr*>>&
        td_array_dims) {
  std::vector<const Expr*> selects;
  const Expr* root = lhs;
  for (; root->kind == ExprKind::kSelect; root = root->base)
    selects.push_back(root);
  std::optional<PatternTarget> target = RootTarget(root, scope, td_array_dims);
  if (target && !target->scope && target->type.kind == DataTypeKind::kNamed) {
    auto typedef_dims = td_array_dims.find(TypeChainKey(target->type));
    if (typedef_dims != td_array_dims.end())
      target->dims.insert(target->dims.end(), typedef_dims->second.begin(),
                          typedef_dims->second.end());
  }
  for (auto it = selects.rbegin(); target && it != selects.rend(); ++it) {
    if (target->first_size || target->dims.empty()) return std::nullopt;
    if ((*it)->index_end == nullptr) {
      target->dims.erase(target->dims.begin());
      continue;
    }
    target->first_size = SliceWidth(*it, scope.constants);
    if (!target->first_size) return std::nullopt;
  }
  return target;
}

void DeclareScopeVariables(const std::vector<ModuleItem*>& items,
                           BodyDeclScopes& decls) {
  for (const ModuleItem* item : items) {
    if (DeclaresVariable(*item))
      decls.DeclareVar(item->name, &item->data_type, &item->unpacked_dims);
  }
}

void CheckAssignedPattern(const Expr* lhs, const Expr* value,
                          const PatternTargetScope& scope,
                          const PatternBodyRules& rules) {
  if (value->kind != ExprKind::kAssignmentPattern) return;
  const std::optional<PatternTarget> kTarget =
      PatternTargetOf(lhs, scope, rules.td_array_dims);
  if (!kTarget) return;
  const ScopeMap& dims = kTarget->scope ? *kTarget->scope : scope.constants;
  const ArrayPatternCheck kCheck{
      .typedefs = rules.typedefs,
      .aggregate_typedefs = rules.aggregate_typedefs,
      .var_types = rules.var_types,
      .constants = {.of_type = dims, .of_value = scope.constants},
      .diag = rules.diag};
  kCheck.CheckTarget(value, *kTarget, value->range.start);
}

static void CheckStmtPattern(const Stmt* st, const BodyDeclScopes& decls,
                             const PatternBodyPlace& place,
                             const PatternBodyRules& rules) {
  const bool kAssigns = st->kind == StmtKind::kBlockingAssign ||
                        st->kind == StmtKind::kNonblockingAssign;
  const bool kDeclares =
      st->kind == StmtKind::kVarDecl && st->var_init != nullptr;
  if (!kAssigns && !kDeclares) return;
  const Expr* value = kAssigns ? st->rhs : st->var_init;
  if (value->kind != ExprKind::kAssignmentPattern) return;
  const ScopeMap kConstants = decls.ConstantsWithin(*place.constants);
  if (kDeclares && place.tree != nullptr) return;
  const std::unordered_map<std::string_view, DataTypeKind> kVarKinds =
      decls.VarKindsWithin(rules.var_types);
  const PatternBodyRules kRules{.typedefs = rules.typedefs,
                                .td_array_dims = rules.td_array_dims,
                                .aggregate_typedefs = rules.aggregate_typedefs,
                                .var_types = kVarKinds,
                                .diag = rules.diag};
  if (kDeclares) {
    const ArrayPatternCheck kCheck{
        .typedefs = kRules.typedefs,
        .aggregate_typedefs = kRules.aggregate_typedefs,
        .var_types = kRules.var_types,
        .constants = {.of_type = kConstants, .of_value = kConstants},
        .diag = kRules.diag};
    kCheck.Check(value, st->var_decl_type, st->var_unpacked_dims,
                 value->range.start);
    return;
  }
  CheckAssignedPattern(st->lhs, value,
                       {.decls = decls,
                        .constants = kConstants,
                        .module = place.module,
                        .tree = place.tree,
                        .cls = place.cls,
                        .unit = place.unit,
                        .typedefs = kRules.typedefs,
                        .class_names = *place.class_names,
                        .unit_constants = *place.unit_constants},
                       kRules);
}

void CheckBodyPatterns(const PatternBody& body, const PatternBodyPlace& place,
                       const PatternBodyRules& rules) {
  BodyDeclScopes decls = *place.outer;
  for (const FunctionArg& arg : body.formals) decls.DeclareFormal(arg);
  const auto kVisit = [&](const Stmt* st) {
    CheckStmtPattern(st, decls, place, rules);
  };
  for (const Stmt* s : body.stmts) decls.Walk(s, kVisit);
}

void CheckClassBodyPatterns(const ClassDecl& cls, const PatternBodyPlace& place,
                            const PatternBodyRules& rules) {
  const ClassBodyPlace kBody =
      OpenClassBody(cls, *place.outer, *place.constants, place.unit);
  PatternBodyPlace inner = place;
  inner.outer = &kBody.decls;
  inner.constants = &kBody.constants;
  inner.cls = &cls;
  for (const ClassMember* m : cls.members) {
    if (m->kind == ClassMemberKind::kMethod)
      CheckBodyPatterns({m->method->func_args, m->method->func_body_stmts},
                        inner, rules);
    if (m->kind == ClassMemberKind::kClassDecl)
      CheckClassBodyPatterns(*m->nested_class, inner, rules);
  }
}

const ClassDecl* ClassAtSite(std::string_view name, const PatternSite& site) {
  for (const ModuleItem* item : site.items) {
    if (item->kind == ModuleItemKind::kClassDecl &&
        item->class_decl->name == name)
      return item->class_decl;
  }
  if (site.classes == nullptr) return nullptr;
  for (const ClassDecl* cls : *site.classes) {
    if (cls->name == name) return cls;
  }
  return nullptr;
}

void CheckScopeItemPatterns(const ModuleItem& item, const PatternSite& site,
                            const PatternBodyPlace& place,
                            const PatternBodyRules& rules) {
  if (item.kind == ModuleItemKind::kClassDecl) {
    CheckClassBodyPatterns(*item.class_decl, place, rules);
    return;
  }
  if (item.kind != ModuleItemKind::kFunctionDecl &&
      item.kind != ModuleItemKind::kTaskDecl)
    return;
  if (item.method_class.empty()) {
    CheckBodyPatterns({item.func_args, item.func_body_stmts}, place, rules);
    return;
  }
  const ClassDecl* cls = ClassAtSite(item.method_class, site);
  if (cls == nullptr) return;
  const ClassBodyPlace kBody =
      OpenClassBody(*cls, *place.outer, *place.constants, place.unit);
  PatternBodyPlace inner = place;
  inner.outer = &kBody.decls;
  inner.constants = &kBody.constants;
  inner.cls = cls;
  CheckBodyPatterns({item.func_args, item.func_body_stmts}, inner, rules);
}

}  // namespace delta
