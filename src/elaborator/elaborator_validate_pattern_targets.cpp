#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <optional>
#include <span>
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
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

PatternTarget ForeignTarget(const DataType& type,
                            const std::vector<Expr*>& dims, ScopeMap scope) {
  return PatternTarget{.type = type,
                       .dims = dims,
                       .scope = std::move(scope),
                       .first_size = std::nullopt};
}

namespace {

PatternTarget DeclaredTarget(const DataType& type,
                             const std::vector<Expr*>& dims) {
  return PatternTarget{.type = type,
                       .dims = dims,
                       .scope = std::nullopt,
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
  const ModuleItem& own_typedef = *kOwn.member->typedef_item;
  target.type = own_typedef.typedef_type;
  target.dims.insert(target.dims.end(), own_typedef.unpacked_dims.begin(),
                     own_typedef.unpacked_dims.end());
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

}  // namespace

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

namespace {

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

const Expr* FreeSelectWithin(const Expr* access, const ScopeMap& constants) {
  const Expr* free = nullptr;
  for (const Expr* e = access;
       e->kind == ExprKind::kMemberAccess || e->kind == ExprKind::kSelect;
       e = e->kind == ExprKind::kSelect ? e->base : e->lhs) {
    if (e->kind == ExprKind::kSelect && !ConstEvalInt(e->index, constants))
      free = e;
  }
  return free;
}

const Expr* NamedPart(const Expr* access, const Expr* free) {
  return free == nullptr ? access : free->base;
}

std::optional<PatternTarget> ThroughFreeSelect(
    std::optional<PatternTarget> target, const Expr* access, const Expr* free,
    const PatternTargetScope& scope) {
  if (free == nullptr) return target;
  std::vector<const Expr*> outside;
  for (const Expr* e = access; e != free->base;
       e = e->kind == ExprKind::kSelect ? e->base : e->lhs)
    outside.push_back(e);
  for (auto it = outside.rbegin(); it != outside.rend(); ++it) {
    target = (*it)->kind == ExprKind::kSelect
                 ? SelectedElements(std::move(target), 1)
                 : MemberOfTarget(target, (*it)->rhs->text, scope);
  }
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
  const Expr* free = FreeSelectWithin(access, scope.constants);
  std::vector<ScopeStep> steps;
  if (root->scope_prefix == "$root")
    steps.push_back({.name = root->scope_prefix, .indices = {}});
  if (!AppendScopeSteps(NamedPart(access, free), scope.constants, steps))
    return std::nullopt;
  const std::span<const ScopeStep> kSteps(steps);
  for (size_t kept = steps.size(); kept > 1; --kept) {
    std::optional<PatternTarget> target =
        PrefixTarget(kSteps.first(kept), scope);
    if (target)
      return ThroughFreeSelect(
          MemberSteps(std::move(target), kSteps.subspan(kept), scope), access,
          free, scope);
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
