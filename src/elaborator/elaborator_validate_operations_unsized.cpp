#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/attached_call_target.h"
#include "elaborator/const_eval.h"
#include "elaborator/design_name_lookup.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_data.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/elaborator_validate_operations.h"
#include "elaborator/net_data_type.h"
#include "elaborator/queue_dim.h"
#include "elaborator/rtlir.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/type_ref_walks.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {
void CheckConcatElementsForUnsized(const Expr* concat, DiagEngine& diag) {
  for (auto* elem : concat->elements) {
    if (elem->kind == ExprKind::kIntegerLiteral) {
      auto tick = elem->text.find('\'');
      if (tick == std::string_view::npos || tick == 0) {
        diag.Error(elem->range.start,
                   "unsized constant is not allowed in a concatenation",
                   Subclause("11.4.12"));
      }
    }
  }
}
}  // namespace

void ElaboratorOperationRules::WalkExprForUnsizedInConcat(const Expr* expr) {
  if (!expr) return;
  if (expr->kind == ExprKind::kConcatenation ||
      (expr->kind == ExprKind::kReplicate && !expr->is_pattern_replication)) {
    CheckConcatElementsForUnsized(expr, diag_);
  }
  WalkExprForUnsizedInConcat(expr->lhs);
  WalkExprForUnsizedInConcat(expr->rhs);
  WalkExprForUnsizedInConcat(expr->condition);
  WalkExprForUnsizedInConcat(expr->true_expr);
  WalkExprForUnsizedInConcat(expr->false_expr);
  for (auto* elem : expr->elements) {
    if (expr->kind == ExprKind::kAssignmentPattern &&
        elem->kind == ExprKind::kConcatenation) {
      for (auto* sub : elem->elements) WalkExprForUnsizedInConcat(sub);
      continue;
    }
    WalkExprForUnsizedInConcat(elem);
  }
  WalkCallArgsForUnsizedInConcat(expr);
}

static bool NamesASubroutine(const Expr& call) {
  const Expr* name = call.lhs;
  if (name == nullptr) return false;
  if (name->kind == ExprKind::kIdentifier) return name->text == call.callee;
  return name->kind == ExprKind::kMemberAccess && name->lhs != nullptr &&
         name->rhs != nullptr && name->rhs->kind == ExprKind::kIdentifier;
}

CallTarget ElaboratorOperationRules::SubroutineCalledBy(
    const Expr* call) const {
  if (!NamesASubroutine(*call)) return {};
  return AttachedCall(*call,
                      ModuleInUnit{.decl = *concat_scope_, .unit = *unit_});
}

static const ClassMember* ClassTypedefNamed(const ClassDecl* cls,
                                            std::string_view name,
                                            const CompilationUnit* unit) {
  for (const auto* c = cls; c != nullptr; c = FindBaseClass(c, unit)) {
    for (const auto* m : c->members) {
      if (m->kind == ClassMemberKind::kTypedef && m->name == name) return m;
    }
  }
  return nullptr;
}

static TypeSite DeclaringSite(const ClassDecl* cls,
                              const CompilationUnit& unit) {
  TypeSite site{.items = &unit.cu_items,
                .end = unit.cu_items.size(),
                .kind = SiteKind::kUnit,
                .outer = nullptr,
                .actuals = nullptr};
  auto take = [cls, &site](const std::vector<ModuleItem*>& items,
                           SiteKind kind) {
    for (const ModuleItem* item : items) {
      if (item->kind == ModuleItemKind::kClassDecl && item->class_decl == cls)
        site = {.items = &items,
                .end = items.size(),
                .kind = kind,
                .outer = nullptr,
                .actuals = nullptr};
    }
  };
  for (const auto* group :
       {&unit.modules, &unit.interfaces, &unit.programs, &unit.checkers}) {
    for (const ModuleDecl* decl : *group) take(decl->items, SiteKind::kModule);
  }
  for (const PackageDecl* pkg : unit.packages)
    take(pkg->items, SiteKind::kPackage);
  return site;
}

static const ModuleItem* TypedefSeenBy(const DataType& type,
                                       const CallTarget& callee,
                                       const CompilationUnit& unit) {
  if (callee.owner == nullptr) return TypedefOf(unit, callee.site, type).item;
  const ClassMember* own =
      type.scope_name.empty()
          ? ClassTypedefNamed(callee.owner, type.type_name, &unit)
          : nullptr;
  if (own != nullptr) return own->typedef_item;
  return TypedefOf(unit, DeclaringSite(callee.owner, unit), type).item;
}

bool ElaboratorOperationRules::FormalIsUnpackedArray(
    const FunctionArg& formal, const CallTarget& callee) const {
  if (!formal.unpacked_dims.empty()) return true;
  if (formal.data_type.kind != DataTypeKind::kNamed) return false;
  const ModuleItem* def = TypedefSeenBy(formal.data_type, callee, *unit_);
  return def != nullptr && !def->unpacked_dims.empty();
}

bool ElaboratorOperationRules::QueueOfArraysDims(
    const std::vector<Expr*>& dims, std::string_view elem_type) const {
  if (!IsQueueDim(dims.front())) return false;
  const Expr* elem_dim = nullptr;
  if (dims.size() > 1) {
    elem_dim = dims[1];
  } else {
    auto it = td_array_dims_.find(elem_type);
    if (it == td_array_dims_.end()) return false;
    elem_dim = it->second.front();
  }
  const TypeShapeTables kTables{.typedefs = typedefs_,
                                .typedef_dims = td_array_dims_,
                                .class_names = class_names_};
  return elem_dim == nullptr || IsQueueDim(elem_dim) ||
         IsFixedSizeUnpackedDim(elem_dim, kTables);
}

std::optional<size_t> ElaboratorOperationRules::QueueOfArraysItemArg(
    const Expr* call) const {
  const Expr* access = call->lhs;
  if (call->kind != ExprKind::kCall || access == nullptr ||
      access->kind != ExprKind::kMemberAccess || access->is_scope_resolution ||
      !NamesQueueOfArrays(access->lhs)) {
    return std::nullopt;
  }
  const std::string_view kMethod = access->rhs->text;
  if (kMethod == "push_back" || kMethod == "push_front") return 0;
  if (kMethod == "insert") return 1;
  return std::nullopt;
}

std::vector<bool> ElaboratorOperationRules::ArgsBoundToUnpackedArrays(
    const Expr* call) const {
  std::vector<bool> out(call->args.size(), false);
  if (std::optional<size_t> item = QueueOfArraysItemArg(call)) {
    out.resize(std::max(out.size(), *item + 1));
    out[*item] = true;
    return out;
  }
  const CallTarget kCallee =
      call->kind == ExprKind::kCall ? SubroutineCalledBy(call) : CallTarget{};
  if (kCallee.subroutine == nullptr) return out;
  const std::vector<FunctionArg>& formals = kCallee.subroutine->func_args;
  const size_t kPositional = call->args.size() - call->arg_names.size();
  for (size_t i = 0; i < formals.size(); ++i) {
    const FunctionArg& formal = formals[i];
    const int kAt = ResolveActualArgIndex(call, i, formal.name, kPositional);
    if (kAt >= 0 && FormalIsUnpackedArray(formal, kCallee))
      out[static_cast<size_t>(kAt)] = true;
  }
  return out;
}

void ElaboratorOperationRules::WalkCallArgsForUnsizedInConcat(
    const Expr* expr) {
  const std::vector<bool> kToArrays = ArgsBoundToUnpackedArrays(expr);
  for (size_t i = 0; i < expr->args.size(); ++i) {
    const Expr* arg = expr->args[i];
    WalkItemsOrExprForUnsizedInConcat(
        arg, kToArrays[i] && arg != nullptr &&
                 arg->kind == ExprKind::kConcatenation);
  }
}

static const ClassMember* FindClassProperty(const ClassDecl* cls,
                                            std::string_view name,
                                            const CompilationUnit* unit) {
  for (const auto* c = cls; c != nullptr; c = FindBaseClass(c, unit)) {
    for (const auto* m : c->members) {
      if (m->kind == ClassMemberKind::kProperty && !m->is_param &&
          m->name == name) {
        return m;
      }
    }
  }
  return nullptr;
}

static bool SelectsQueueElement(
    const Expr* sel,
    const std::unordered_map<std::string_view, ElaboratorData::VarArrayInfo>&
        arrays) {
  if (sel->index_end != nullptr || sel->base == nullptr ||
      sel->base->kind != ExprKind::kIdentifier) {
    return false;
  }
  auto it = arrays.find(sel->base->text);
  return it != arrays.end() && it->second.elements_are_queues;
}

static std::optional<bool> BlockDeclIsArray(
    const std::vector<ConcatBlockDecl>& decls, std::string_view name) {
  for (auto it = decls.rbegin(); it != decls.rend(); ++it) {
    if (it->name == name) return !it->dims->empty();
  }
  return std::nullopt;
}

static size_t TypedefUnpackedDims(const std::vector<ModuleItem*>& items,
                                  std::string_view type_name) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kTypedef && item->name == type_name)
      return item->unpacked_dims.size();
  }
  return 0;
}

static size_t DeclaredUnpackedDims(const std::vector<ModuleItem*>& items,
                                   std::string_view name) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl && item->name == name) {
      return item->unpacked_dims.size() +
             TypedefUnpackedDims(items, item->data_type.type_name);
    }
  }
  return 0;
}

static size_t ScopeUnpackedDims(const ModuleDecl& decl, std::string_view name) {
  for (const PortDecl& port : decl.ports) {
    if (port.name == name) return port.unpacked_dims.size();
  }
  return DeclaredUnpackedDims(decl.items, name);
}

static void AppendInstancePath(const Expr* e,
                               std::vector<std::string_view>& path) {
  if (e->kind == ExprKind::kMemberAccess) {
    AppendInstancePath(e->lhs, path);
    path.push_back(e->rhs->text);
    return;
  }
  if (e->kind == ExprKind::kSelect) {
    AppendInstancePath(e->base, path);
    return;
  }
  path.push_back(e->text);
}

bool ElaboratorOperationRules::SelectsArrayElementArray(const Expr* sel) const {
  if (SelectsQueueElement(sel, var_array_info_)) return true;
  size_t selects = 0;
  size_t elements = 0;
  for (; sel->kind == ExprKind::kSelect; sel = sel->base) {
    ++selects;
    if (sel->index_end == nullptr) ++elements;
  }
  size_t dims = 0;
  if (sel->kind == ExprKind::kMemberAccess) {
    dims = MemberUnpackedDims(sel);
  } else if (sel->kind == ExprKind::kIdentifier) {
    auto it = var_array_info_.find(sel->text);
    if (it != var_array_info_.end()) dims = it->second.num_unpacked_dims;
  }
  return dims > elements && dims >= selects;
}

std::optional<size_t> ElaboratorOperationRules::StructMemberUnpackedDims(
    const Expr* lhs) const {
  auto st = concat_target_types_.find(lhs->lhs->text);
  if (st == concat_target_types_.end()) return std::nullopt;
  const std::vector<StructMember>* members =
      StructMembersOf(*st->second, typedefs_);
  if (members == nullptr) return std::nullopt;
  size_t dims = 0;
  for (const StructMember& m : *members) {
    if (m.name == lhs->rhs->text) dims = m.unpacked_dims.size();
  }
  return dims;
}

size_t ElaboratorOperationRules::ClassPropertyUnpackedDims(
    std::string_view cls_name, std::string_view name) const {
  const TypeSite kScope{.items = &concat_scope_->items,
                        .end = concat_scope_->items.size(),
                        .kind = SiteKind::kModule,
                        .outer = nullptr,
                        .actuals = nullptr};
  const ClassMember* prop =
      FindClassProperty(ClassIn(*unit_, kScope, cls_name), name, unit_);
  return prop == nullptr ? 0 : prop->unpacked_dims.size();
}

const ModuleDecl* ElaboratorOperationRules::InterfaceNamedBy(
    std::string_view root) const {
  std::string_view type_name;
  auto var = concat_target_types_.find(root);
  if (var != concat_target_types_.end() &&
      var->second->kind == DataTypeKind::kVirtualInterface)
    type_name = var->second->type_name;
  for (const PortDecl& port : concat_scope_->ports) {
    if (port.is_interface_port && port.name == root)
      type_name = port.data_type.type_name;
  }
  return type_name.empty() ? nullptr : FindDefinition(unit_, type_name);
}

const ModuleDecl* ElaboratorOperationRules::InstanceScopeOf(
    const Expr* access, std::vector<std::string_view>& path) const {
  AppendInstancePath(access, path);
  const ModuleDecl* start = InterfaceNamedBy(path.front());
  if (start == nullptr) {
    start = concat_scope_;
    if (path.front() != concat_scope_->name)
      path.insert(path.begin(), concat_scope_->name);
  }
  return ModuleAlongPath(unit_, start, path);
}

size_t ElaboratorOperationRules::InstanceUnpackedDims(
    const Expr* access) const {
  std::vector<std::string_view> path;
  const ModuleDecl* decl = InstanceScopeOf(access, path);
  return decl == nullptr ? 0 : ScopeUnpackedDims(*decl, path.back());
}

static ConcatBlockDecl DeclOf(std::string_view name,
                              const std::vector<Expr*>& dims,
                              const DataType& type) {
  return ConcatBlockDecl{.name = name,
                         .dims = &dims,
                         .type_name = type.type_name,
                         .type_ref = type.written_type_ref,
                         .type = &type,
                         .selects = 0};
}

static std::optional<ConcatBlockDecl> VarDeclIn(
    const std::vector<ModuleItem*>& items, std::string_view name) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl && item->name == name)
      return DeclOf(item->name, item->unpacked_dims, item->data_type);
  }
  return std::nullopt;
}

static std::optional<ConcatBlockDecl> PortOrVarIn(const ModuleDecl& decl,
                                                  std::string_view name) {
  if (auto var = VarDeclIn(decl.items, name)) return var;
  for (const PortDecl& port : decl.ports) {
    if (port.name == name)
      return DeclOf(port.name, port.unpacked_dims, port.data_type);
  }
  return std::nullopt;
}

static std::optional<ConcatBlockDecl> PackageVar(const CompilationUnit& unit,
                                                 std::string_view pkg_name,
                                                 std::string_view name) {
  for (const PackageDecl* pkg : unit.packages) {
    if (pkg->name == pkg_name) return VarDeclIn(pkg->items, name);
  }
  return std::nullopt;
}

static std::optional<ConcatBlockDecl> ImportedVar(
    const std::vector<ModuleItem*>& items, std::string_view name,
    const CompilationUnit& unit) {
  std::optional<ConcatBlockDecl> wildcard;
  for (const ModuleItem* item : items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& imp = item->import_item;
    if (!imp.is_wildcard && imp.item_name == name)
      return PackageVar(unit, imp.package_name, name);
    if (imp.is_wildcard && !wildcard)
      wildcard = PackageVar(unit, imp.package_name, name);
  }
  return wildcard;
}

static std::optional<ConcatBlockDecl> PropertyDeclIn(
    const ClassDecl* cls, std::string_view name, const CompilationUnit* unit) {
  for (const auto* c = cls; c != nullptr; c = FindBaseClass(c, unit)) {
    for (const auto* m : c->members) {
      if (m->kind == ClassMemberKind::kProperty && m->name == name)
        return DeclOf(m->name, m->unpacked_dims, m->data_type);
    }
  }
  return std::nullopt;
}

static TypeSite ModuleSite(const ModuleDecl& decl) {
  return TypeSite{.items = &decl.items,
                  .end = decl.items.size(),
                  .kind = SiteKind::kModule,
                  .outer = nullptr,
                  .actuals = nullptr};
}

static std::vector<const ClassDecl*> ClassesDeclaredIn(const ModuleDecl& decl) {
  std::vector<const ClassDecl*> classes;
  for (const ModuleItem* item : decl.items) {
    if (item->kind == ModuleItemKind::kClassDecl)
      classes.push_back(item->class_decl);
  }
  return classes;
}

static const DataType* TypeParamType(const RtlirModule& mod,
                                     std::string_view name) {
  for (const RtlirParamDecl& param : mod.params) {
    if (param.is_type_param && param.name == name) return param.resolved_type;
  }
  return nullptr;
}

static const ClassDecl* ClassOfSited(
    const CompilationUnit& unit, const SitedType& named,
    const std::vector<const ClassDecl*>& local) {
  return named.type->scope_name.empty()
             ? ClassIn(unit, named.site, named.type->type_name)
             : ClassOfDeclaredType(*named.type, local, &unit);
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::ClassPropertyDecl(
    std::string_view cls_name, std::string_view name) const {
  return PropertyDeclIn(ClassIn(*unit_, ModuleSite(*concat_scope_), cls_name),
                        name, unit_);
}

const ClassDecl* ElaboratorOperationRules::DeclaredClass(
    const DataType& type) const {
  const TypeSite kSite = ModuleSite(*concat_scope_);
  const std::vector<const ClassDecl*> kLocal =
      ClassesDeclaredIn(*concat_scope_);
  const SitedType kNamed =
      ThroughTypedefsAt(*unit_, {.type = &type, .site = kSite, .dims = 0});
  if (const ClassDecl* cls = ClassOfSited(*unit_, kNamed, kLocal)) return cls;
  const DataType* bound = TypeParamType(*type_ref_mod_, kNamed.type->type_name);
  if (bound == nullptr) return nullptr;
  return ClassOfSited(
      *unit_,
      ThroughTypedefsAt(*unit_, {.type = bound, .site = kSite, .dims = 0}),
      kLocal);
}

static void AppendScopeNames(const Expr* e,
                             std::vector<std::string_view>& out) {
  if (e->kind == ExprKind::kMemberAccess) {
    AppendScopeNames(e->lhs, out);
    out.push_back(e->rhs->text);
    return;
  }
  out.push_back(e->text);
}

const ClassDecl* ElaboratorOperationRules::ClassNamedBy(
    const Expr* prefix) const {
  std::vector<std::string_view> names;
  AppendScopeNames(prefix->lhs, names);
  DataType chain;
  chain.kind = DataTypeKind::kNamed;
  chain.type_name = prefix->rhs->text;
  chain.scope_name = names.back();
  names.pop_back();
  chain.outer_scope_names = std::move(names);
  return ClassOfDeclaredType(chain, ClassesDeclaredIn(*concat_scope_), unit_);
}

ConcatBlockDecl ElaboratorOperationRules::StructMemberDecl(
    const StructMember& member) const {
  const DataType* type = member.nested_type;
  if (type == nullptr) {
    DataType named;
    named.kind = member.type_kind;
    named.type_name = member.type_name;
    named.scope_name = member.scope_name;
    named.outer_scope_names = member.outer_scope_names;
    type = arena_.Create<DataType>(std::move(named));
  }
  return ConcatBlockDecl{.name = member.name,
                         .dims = &member.unpacked_dims,
                         .type_name = member.type_name,
                         .type_ref = nullptr,
                         .type = type,
                         .selects = 0};
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::MemberDeclOf(
    const ConcatBlockDecl& holder, std::string_view member,
    std::size_t hops) const {
  if (std::optional<ConcatBlockDecl> referenced = TypeReferenced(holder, hops))
    return MemberDeclOf(*referenced, member, hops + 1);
  if (const std::vector<StructMember>* members =
          StructMembersOf(*holder.type, typedefs_)) {
    for (const StructMember& m : *members) {
      if (m.name == member) return StructMemberDecl(m);
    }
  }
  return PropertyDeclIn(DeclaredClass(*holder.type), member, unit_);
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::NamedQueueDecl(
    std::string_view name) const {
  for (auto it = block_decls_.rbegin(); it != block_decls_.rend(); ++it) {
    if (it->name == name) return *it;
  }
  if (auto own = PortOrVarIn(*concat_scope_, name)) return own;
  if (auto imported = ImportedVar(concat_scope_->items, name, *unit_))
    return imported;
  if (auto in_unit = VarDeclIn(unit_->cu_items, name)) return in_unit;
  return ImportedVar(unit_->cu_items, name, *unit_);
}

namespace {

struct NameStep {
  std::string_view name;
  std::string instance_suffix;
  std::string block_suffix;
};

bool AppendNameSteps(const Expr* e, const ScopeMap& constants,
                     std::vector<NameStep>& steps) {
  if (e->kind == ExprKind::kSelect) {
    const std::optional<int64_t> kIndex = ConstEvalInt(e->index, constants);
    if (!kIndex || !AppendNameSteps(e->base, constants, steps)) return false;
    steps.back().instance_suffix += std::format("[{}]", *kIndex);
    steps.back().block_suffix += std::format("_{}", *kIndex);
    return true;
  }
  if (e->kind == ExprKind::kMemberAccess) {
    if (!AppendNameSteps(e->lhs, constants, steps)) return false;
    steps.push_back(
        {.name = e->rhs->text, .instance_suffix = {}, .block_suffix = {}});
    return true;
  }
  steps.push_back({.name = e->text, .instance_suffix = {}, .block_suffix = {}});
  return true;
}

struct ElaboratedScope {
  const RtlirModule* mod = nullptr;
  std::string prefix;
};

ElaboratedScope EnterScope(const ElaboratedScope& scope, const NameStep& step) {
  const std::string kInstance =
      std::format("{}{}{}", scope.prefix, step.name, step.instance_suffix);
  for (const RtlirModuleInst& child : scope.mod->children) {
    if (child.inst_name == kInstance)
      return {.mod = child.resolved, .prefix = {}};
  }
  return {.mod = scope.mod,
          .prefix = std::format("{}{}{}_", scope.prefix, step.name,
                                step.block_suffix)};
}

std::optional<ConcatBlockDecl> VarDeclAt(const std::vector<ModuleItem*>& items,
                                         std::string_view name,
                                         const SourceLoc& loc);

std::optional<ConcatBlockDecl> VarDeclInBranches(const ModuleItem& item,
                                                 std::string_view name,
                                                 const SourceLoc& loc) {
  if (auto in_body = VarDeclAt(item.gen_body, name, loc)) return in_body;
  if (item.gen_else != nullptr) {
    if (auto in_else = VarDeclAt({item.gen_else}, name, loc)) return in_else;
  }
  for (const GenerateCaseItem& branch : item.gen_case_items) {
    if (auto in_branch = VarDeclAt(branch.body, name, loc)) return in_branch;
  }
  return std::nullopt;
}

std::optional<ConcatBlockDecl> VarDeclAt(const std::vector<ModuleItem*>& items,
                                         std::string_view name,
                                         const SourceLoc& loc) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl && item->name == name &&
        std::tie(item->loc.file_id, item->loc.line, item->loc.column) ==
            std::tie(loc.file_id, loc.line, loc.column))
      return DeclOf(item->name, item->unpacked_dims, item->data_type);
    if (auto in_branch = VarDeclInBranches(*item, name, loc)) return in_branch;
  }
  return std::nullopt;
}

}  // namespace

std::optional<ConcatBlockDecl> ElaboratorOperationRules::GenerateBlockDecl(
    const Expr* access) const {
  std::vector<NameStep> steps;
  if (!AppendNameSteps(access->lhs, replicate_multiplier_scope_, steps))
    return std::nullopt;
  if (steps.front().name == concat_scope_->name) steps.erase(steps.begin());
  ElaboratedScope scope{.mod = type_ref_mod_, .prefix = {}};
  for (const NameStep& step : steps) scope = EnterScope(scope, step);
  const std::string kName =
      std::format("{}{}", scope.prefix, access->rhs->text);
  for (const RtlirVariable& var : scope.mod->variables) {
    if (var.name == kName)
      return VarDeclAt(scope.mod->decl->items, access->rhs->text, var.loc);
  }
  return std::nullopt;
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::MemberQueueDecl(
    const Expr* access) const {
  const std::string_view kMember = access->rhs->text;
  if (access->is_scope_resolution) {
    if (access->lhs->kind == ExprKind::kMemberAccess)
      return PropertyDeclIn(ClassNamedBy(access->lhs), kMember, unit_);
    if (auto in_package = PackageVar(*unit_, access->lhs->text, kMember))
      return in_package;
    return ClassPropertyDecl(access->lhs->text, kMember);
  }
  if (std::optional<ConcatBlockDecl> holder = ReceiverDecl(access->lhs)) {
    if (auto member = MemberDeclOf(*holder, kMember, 0)) return member;
  }
  std::vector<std::string_view> path;
  if (const ModuleDecl* decl = InstanceScopeOf(access, path))
    return PortOrVarIn(*decl, path.back());
  return GenerateBlockDecl(access);
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::ReceiverDecl(
    const Expr* receiver) const {
  if (receiver->kind == ExprKind::kSelect) {
    std::optional<ConcatBlockDecl> whole = ReceiverDecl(receiver->base);
    if (whole) ++whole->selects;
    return whole;
  }
  if (receiver->kind == ExprKind::kIdentifier) {
    return receiver->scope_prefix == "$unit"
               ? VarDeclIn(unit_->cu_items, receiver->text)
               : NamedQueueDecl(receiver->text);
  }
  if (receiver->kind == ExprKind::kMemberAccess)
    return MemberQueueDecl(receiver);
  return std::nullopt;
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::TypeReferenced(
    const ConcatBlockDecl& decl, std::size_t hops) const {
  const Expr* operand = decl.type_ref == nullptr || hops == kMaxTypeRefHops
                            ? nullptr
                            : TypeRefOperand(decl.type_ref);
  return operand == nullptr ? std::nullopt : ReceiverDecl(operand);
}

ConcatBlockShape ElaboratorOperationRules::ShapeOfDecl(
    const ConcatBlockDecl& decl, std::size_t hops) const {
  ConcatBlockShape shape{.dims = *decl.dims, .element = decl.type_name};
  std::optional<ConcatBlockDecl> referenced = TypeReferenced(decl, hops);
  if (referenced) {
    const ConcatBlockShape kInner = ShapeOfDecl(*referenced, hops + 1);
    shape.dims.insert(shape.dims.end(), kInner.dims.begin(), kInner.dims.end());
    shape.element = kInner.element;
  } else if (auto whole = td_array_dims_.find(NamedTypeKey(*decl.type));
             whole != td_array_dims_.end()) {
    shape.dims.insert(shape.dims.end(), whole->second.begin(),
                      whole->second.end());
    auto base = typedefs_.find(whole->first);
    shape.element =
        base == typedefs_.end() ? std::string_view{} : base->second.type_name;
  } else if (const DataType* bound =
                 hops == kMaxTypeRefHops
                     ? nullptr
                     : TypeParamType(*type_ref_mod_, decl.type_name)) {
    static const std::vector<Expr*> kNoDims;
    const ConcatBlockShape kBound =
        ShapeOfDecl({.name = decl.name,
                     .dims = &kNoDims,
                     .type_name = bound->type_name,
                     .type_ref = bound->written_type_ref,
                     .type = bound,
                     .selects = 0},
                    hops + 1);
    shape.dims.insert(shape.dims.end(), kBound.dims.begin(), kBound.dims.end());
    shape.element = kBound.element;
  }
  const std::size_t kSelected = std::min(decl.selects, shape.dims.size());
  shape.dims.erase(shape.dims.begin(),
                   shape.dims.begin() + static_cast<std::ptrdiff_t>(kSelected));
  return shape;
}

bool ElaboratorOperationRules::NamesQueueOfArrays(const Expr* receiver) const {
  std::optional<ConcatBlockDecl> decl = ReceiverDecl(receiver);
  if (!decl) return false;
  const ConcatBlockShape kShape = ShapeOfDecl(*decl, 0);
  return !kShape.dims.empty() && QueueOfArraysDims(kShape.dims, kShape.element);
}

size_t ElaboratorOperationRules::MemberUnpackedDims(const Expr* access) const {
  if (access->lhs->kind == ExprKind::kIdentifier) {
    if (auto member_dims = StructMemberUnpackedDims(access))
      return *member_dims;
    if (access->is_scope_resolution) {
      if (class_names_.count(access->lhs->text) > 0)
        return ClassPropertyUnpackedDims(access->lhs->text, access->rhs->text);
      const PackageDecl* pkg = FindPackage(unit_, access->lhs->text);
      return pkg == nullptr
                 ? 0
                 : DeclaredUnpackedDims(pkg->items, access->rhs->text);
    }
    auto it = class_var_types_.find(access->lhs->text);
    if (it != class_var_types_.end())
      return ClassPropertyUnpackedDims(it->second, access->rhs->text);
  }
  return InstanceUnpackedDims(access);
}

bool ElaboratorOperationRules::IsUnpackedArrayConcatTarget(
    const Expr* lhs) const {
  if (lhs == nullptr) return false;
  if (lhs->kind == ExprKind::kIdentifier) {
    if (auto is_array = BlockDeclIsArray(block_decls_, lhs->text))
      return *is_array;
    return var_array_info_.count(lhs->text) > 0;
  }
  if (lhs->kind == ExprKind::kSelect) return SelectsArrayElementArray(lhs);
  return lhs->kind == ExprKind::kMemberAccess && MemberUnpackedDims(lhs) > 0;
}

void ElaboratorOperationRules::CheckBlockVarInitUnsizedInConcat(const Stmt* s) {
  if (s->kind != StmtKind::kVarDecl || s->var_init == nullptr) return;
  if (s->var_init->kind == ExprKind::kConcatenation &&
      !s->var_unpacked_dims.empty()) {
    for (auto* elem : s->var_init->elements) WalkExprForUnsizedInConcat(elem);
    return;
  }
  WalkExprForUnsizedInConcat(s->var_init);
}

void ElaboratorOperationRules::WalkItemsOrExprForUnsizedInConcat(
    const Expr* e, bool is_array_concat) {
  if (!is_array_concat) {
    WalkExprForUnsizedInConcat(e);
    return;
  }
  for (auto* elem : e->elements) WalkExprForUnsizedInConcat(elem);
}

void ElaboratorOperationRules::WalkStmtsForUnsizedInConcat(const Stmt* s) {
  if (!s) return;
  CheckBlockVarInitUnsizedInConcat(s);

  bool is_concat_assign = s->rhs && s->rhs->kind == ExprKind::kConcatenation &&
                          (s->kind == StmtKind::kBlockingAssign ||
                           s->kind == StmtKind::kNonblockingAssign);
  bool is_array_concat_rhs =
      is_concat_assign && IsUnpackedArrayConcatTarget(s->lhs);
  if (is_concat_assign && !is_array_concat_rhs && s->rhs->elements.empty() &&
      s->lhs->kind == ExprKind::kIdentifier) {
    diag_.Error(s->rhs->range.start,
                "an empty concatenation, {}, is assigned only to an unpacked "
                "array",
                Subclause("10.10"));
  }
  WalkItemsOrExprForUnsizedInConcat(s->rhs, is_array_concat_rhs);
  WalkExprForUnsizedInConcat(s->lhs);
  WalkItemsOrExprForUnsizedInConcat(
      s->expr, s->kind == StmtKind::kReturn && returns_unpacked_array_ &&
                   s->expr->kind == ExprKind::kConcatenation);
  WalkExprForUnsizedInConcat(s->condition);
  WalkExprForUnsizedInConcat(s->assert_expr);
  size_t mark = block_decls_.size();
  ForEachChildStmt(
      s, [this](Stmt* const& sub) { WalkStmtsForUnsizedInConcat(sub); });
  block_decls_.resize(mark);
  if (s->kind == StmtKind::kVarDecl)
    block_decls_.push_back(
        DeclOf(s->var_name, s->var_unpacked_dims, s->var_decl_type));
}

void ElaboratorOperationRules::ValidateUnsizedInConcat(const ModuleDecl* decl) {
  concat_scope_ = decl;
  concat_target_types_.clear();
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kVarDecl)
      concat_target_types_[item->name] = &item->data_type;
  }
  for (const auto* item : decl->items) {
    bool is_proc = IsProceduralItemKind(item->kind);
    if (is_proc && item->body) {
      WalkStmtsForUnsizedInConcat(item->body);
    }
    if (item->kind == ModuleItemKind::kContAssign)
      CheckContAssignUnsizedInConcat(item);
    CheckVarInitUnsizedInConcat(item);
    returns_unpacked_array_ = !item->return_array_dims.empty();
    for (const auto& arg : item->func_args)
      block_decls_.push_back(
          DeclOf(arg.name, arg.unpacked_dims, arg.data_type));
    for (const Stmt* s : item->func_body_stmts) WalkStmtsForUnsizedInConcat(s);
    block_decls_.clear();
  }
  for (const auto& p : decl->params) {
    WalkExprForUnsizedInConcat(p.second);
  }
}

void ElaboratorOperationRules::CheckContAssignUnsizedInConcat(
    const ModuleItem* item) {
  WalkExprForUnsizedInConcat(item->assign_lhs);
  const Expr* rhs = item->assign_rhs;
  if (rhs->kind == ExprKind::kConcatenation &&
      IsUnpackedArrayConcatTarget(item->assign_lhs)) {
    for (auto* elem : rhs->elements) WalkExprForUnsizedInConcat(elem);
    return;
  }
  WalkExprForUnsizedInConcat(rhs);
}

void ElaboratorOperationRules::CheckVarInitUnsizedInConcat(
    const ModuleItem* item) {
  if (!item->init_expr) return;
  if (item->init_expr->kind == ExprKind::kConcatenation &&
      var_array_info_.count(item->name)) {
    for (auto* elem : item->init_expr->elements)
      WalkExprForUnsizedInConcat(elem);
    return;
  }
  WalkExprForUnsizedInConcat(item->init_expr);
}

}  // namespace delta
