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
#include "parser/ast_type.h"

namespace delta {

namespace {
void ReportUnsizedConstant(SourceLoc loc, DiagEngine& diag) {
  diag.Error(loc, "unsized constant is not allowed in a concatenation",
             Subclause("11.4.12"));
}

void CheckConcatElementsForUnsized(const Expr* concat, DiagEngine& diag) {
  for (auto* elem : concat->elements) {
    if (elem->kind == ExprKind::kIntegerLiteral) {
      auto tick = elem->text.find('\'');
      if (tick == std::string_view::npos || tick == 0) {
        ReportUnsizedConstant(elem->range.start, diag);
      }
    }
  }
}

bool IsDefaultCorrespondence(const Expr& pattern, std::size_t i) {
  return i < pattern.pattern_keys.size() &&
         pattern.pattern_keys[i]->text == "default";
}
}  // namespace

void ElaboratorOperationRules::ReportUnsizedConcatItems(
    const std::vector<SourceLoc>& found) {
  for (const SourceLoc kLoc : found) ReportUnsizedConstant(kLoc, diag_);
}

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
  WalkExprForUnsizedInConcat(expr->base);
  WalkExprForUnsizedInConcat(expr->index);
  WalkExprForUnsizedInConcat(expr->index_end);
  WalkExprForUnsizedInConcat(expr->with_expr);
  WalkExprForUnsizedInConcat(expr->repeat_count);
  WalkExprForUnsizedInConcat(expr->stream_range);
  for (std::size_t i = 0; i < expr->elements.size(); ++i) {
    const Expr* elem = expr->elements[i];
    if (expr->kind == ExprKind::kAssignmentPattern &&
        elem->kind == ExprKind::kConcatenation &&
        !IsDefaultCorrespondence(*expr, i)) {
      for (auto* sub : elem->elements) WalkExprForUnsizedInConcat(sub);
      continue;
    }
    WalkExprForUnsizedInConcat(elem);
  }
  if (expr->inline_constraint != nullptr)
    WalkConstraintsForUnsizedInConcat(
        expr->inline_constraint->constraint_items);
  WalkCallArgsForUnsizedInConcat(expr);
}

static bool NamesASubroutine(const Expr& call) {
  const Expr* name = call.lhs;
  if (name == nullptr) return false;
  if (name->kind == ExprKind::kIdentifier) return name->text == call.callee;
  return name->kind == ExprKind::kMemberAccess;
}

CallTarget ElaboratorOperationRules::SubroutineCalledBy(
    const Expr* call) const {
  if (!NamesASubroutine(*call)) return {};
  const Expr* name = call->lhs;
  if (name->kind == ExprKind::kMemberAccess && !name->is_scope_resolution) {
    if (std::optional<ConcatBlockDecl> handle = ReceiverDecl(name->lhs)) {
      const CallTarget kMethod = MethodCallTarget(DeclaredClass(*handle->type),
                                                  name->rhs->text, *unit_);
      if (kMethod.subroutine != nullptr) return kMethod;
    }
  }
  return AttachedCallIn(*call, ItemsInUnit{.items = *concat_items_,
                                           .kind = concat_site_kind_,
                                           .cls = concat_class_,
                                           .unit = *unit_});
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
  if (sel->index_end != nullptr || sel->base->kind != ExprKind::kIdentifier) {
    return false;
  }
  auto it = arrays.find(sel->base->text);
  return it != arrays.end() && it->second.elements_are_queues;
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
  const ClassMember* prop =
      FindClassProperty(ClassIn(*unit_, ConcatSite(), cls_name), name, unit_);
  return prop == nullptr ? 0 : prop->unpacked_dims.size();
}

const ModuleDecl* ElaboratorOperationRules::InterfaceNamedBy(
    std::string_view root) const {
  std::string_view type_name;
  const DataType* type = nullptr;
  if (std::optional<ConcatBlockDecl> local = LocalDeclOf(root)) {
    type = local->type;
  } else if (auto var = concat_target_types_.find(root);
             var != concat_target_types_.end()) {
    type = var->second;
  }
  if (type != nullptr && type->kind == DataTypeKind::kVirtualInterface)
    type_name = type->type_name;
  if (concat_scope_ != nullptr) {
    for (const PortDecl& port : concat_scope_->ports) {
      if (port.is_interface_port && port.name == root)
        type_name = port.data_type.type_name;
    }
  }
  return type_name.empty() ? nullptr : FindDefinition(unit_, type_name);
}

const ModuleDecl* ElaboratorOperationRules::InstanceScopeOf(
    const Expr* access, std::vector<std::string_view>& path) const {
  AppendInstancePath(access, path);
  const ModuleDecl* start = InterfaceNamedBy(path.front());
  if (start == nullptr && concat_scope_ == nullptr) {
    const RtlirModule* top = ConcatTopNamed(path.front());
    start = top == nullptr ? nullptr : top->decl;
  } else if (start == nullptr) {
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

static std::optional<ConcatBlockDecl> VarDeclIn(
    const std::vector<ModuleItem*>& items, std::string_view name) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl && item->name == name)
      return ConcatDeclOf(item->name, item->unpacked_dims, item->data_type);
  }
  return std::nullopt;
}

static std::optional<ConcatBlockDecl> PortOrVarIn(const ModuleDecl& decl,
                                                  std::string_view name) {
  if (auto var = VarDeclIn(decl.items, name)) return var;
  for (const PortDecl& port : decl.ports) {
    if (port.name == name)
      return ConcatDeclOf(port.name, port.unpacked_dims, port.data_type);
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
        return ConcatDeclOf(m->name, m->unpacked_dims, m->data_type);
    }
  }
  return std::nullopt;
}

TypeSite ElaboratorOperationRules::ConcatSite() const {
  return TypeSite{.items = concat_items_,
                  .end = concat_items_->size(),
                  .kind = concat_site_kind_,
                  .outer = nullptr,
                  .actuals = nullptr};
}

std::vector<const ClassDecl*> ElaboratorOperationRules::ConcatClasses() const {
  std::vector<const ClassDecl*> classes;
  for (const ModuleItem* item : *concat_items_) {
    if (item->kind == ModuleItemKind::kClassDecl)
      classes.push_back(item->class_decl);
  }
  return classes;
}

static const DataType* TypeParamType(const RtlirModule* mod,
                                     std::string_view name) {
  if (mod == nullptr) return nullptr;
  for (const RtlirParamDecl& param : mod->params) {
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
  return PropertyDeclIn(ClassIn(*unit_, ConcatSite(), cls_name), name, unit_);
}

const ClassDecl* ElaboratorOperationRules::DeclaredClass(
    const DataType& type) const {
  const TypeSite kSite = ConcatSite();
  const std::vector<const ClassDecl*> kLocal = ConcatClasses();
  const SitedType kNamed =
      ThroughTypedefsAt(*unit_, {.type = &type, .site = kSite, .dims = 0});
  if (const ClassDecl* cls = ClassOfSited(*unit_, kNamed, kLocal)) return cls;
  const DataType* bound = TypeParamType(type_ref_mod_, kNamed.type->type_name);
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
  return ClassOfDeclaredType(chain, ConcatClasses(), unit_);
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
                         .dims_taken = false,
                         .selects = 0};
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::MemberDeclOf(
    const ConcatBlockDecl& holder, std::string_view member,
    TypesFollowed& followed) const {
  const bool kFirst = followed.insert(holder.type).second;
  const std::optional<ConcatBlockDecl> kReferenced =
      kFirst ? TypeReferenced(holder) : std::nullopt;
  if (kReferenced) return MemberDeclOf(*kReferenced, member, followed);
  if (const std::vector<StructMember>* members =
          StructMembersOf(*holder.type, typedefs_)) {
    for (const StructMember& m : *members) {
      if (m.name == member) return StructMemberDecl(m);
    }
  }
  const std::optional<ConcatBlockDecl> kDef =
      kFirst ? SiteTypedefDecl(*holder.type) : std::nullopt;
  if (kDef) return MemberDeclOf(*kDef, member, followed);
  return PropertyDeclIn(DeclaredClass(*holder.type), member, unit_);
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::LocalDeclOf(
    std::string_view name) const {
  for (auto it = block_decls_.rbegin(); it != block_decls_.rend(); ++it) {
    if (it->name == name) return *it;
  }
  return PropertyDeclIn(concat_class_, name, unit_);
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::NamedQueueDecl(
    std::string_view name) const {
  if (auto local = LocalDeclOf(name)) return local;
  if (auto own = concat_scope_ != nullptr ? PortOrVarIn(*concat_scope_, name)
                                          : VarDeclIn(*concat_items_, name))
    return own;
  if (auto imported = ImportedVar(*concat_items_, name, *unit_))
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
      return ConcatDeclOf(item->name, item->unpacked_dims, item->data_type);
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
  const RtlirModule* start = type_ref_mod_;
  if (concat_scope_ == nullptr) {
    start = ConcatTopNamed(steps.front().name);
    steps.erase(steps.begin());
  } else if (steps.front().name == concat_scope_->name) {
    steps.erase(steps.begin());
  }
  if (start == nullptr) return std::nullopt;
  ElaboratedScope scope{.mod = start, .prefix = {}};
  for (const NameStep& step : steps) scope = EnterScope(scope, step);
  const std::string kName =
      std::format("{}{}", scope.prefix, access->rhs->text);
  for (const RtlirVariable& var : scope.mod->variables) {
    if (var.name == kName)
      return VarDeclAt(scope.mod->decl->items, access->rhs->text, var.loc);
  }
  return std::nullopt;
}

const RtlirModule* ElaboratorOperationRules::ConcatTopNamed(
    std::string_view name) const {
  const auto kTop = std::ranges::find_if(
      *concat_tops_,
      [name](const RtlirModule* top) { return top->decl->name == name; });
  return kTop == concat_tops_->end() ? nullptr : *kTop;
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::ClassSelfMemberDecl(
    const Expr* access) const {
  if (concat_class_ == nullptr || access->is_scope_resolution ||
      access->lhs->kind != ExprKind::kIdentifier)
    return std::nullopt;
  const std::string_view kMember = access->rhs->text;
  if (access->lhs->text == "this")
    return PropertyDeclIn(concat_class_, kMember, unit_);
  if (access->lhs->text == "super")
    return PropertyDeclIn(FindBaseClass(concat_class_, unit_), kMember, unit_);
  return std::nullopt;
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::MemberQueueDecl(
    const Expr* access) const {
  const std::string_view kMember = access->rhs->text;
  if (auto own = ClassSelfMemberDecl(access)) return own;
  if (access->is_scope_resolution) {
    if (access->lhs->kind == ExprKind::kMemberAccess)
      return PropertyDeclIn(ClassNamedBy(access->lhs), kMember, unit_);
    if (auto in_package = PackageVar(*unit_, access->lhs->text, kMember))
      return in_package;
    return ClassPropertyDecl(access->lhs->text, kMember);
  }
  if (std::optional<ConcatBlockDecl> holder = ReceiverDecl(access->lhs)) {
    TypesFollowed followed;
    if (auto member = MemberDeclOf(*holder, kMember, followed)) return member;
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
    const ConcatBlockDecl& decl) const {
  const Expr* operand =
      decl.type_ref == nullptr ? nullptr : TypeRefOperand(decl.type_ref);
  return operand == nullptr ? std::nullopt : ReceiverDecl(operand);
}

ConcatBlockShape ElaboratorOperationRules::ShapeOfDecl(
    const ConcatBlockDecl& decl) const {
  TypesFollowed followed;
  return ShapeFollowing(decl, followed);
}

ConcatBlockShape ElaboratorOperationRules::ShapeFollowing(
    const ConcatBlockDecl& decl, TypesFollowed& followed) const {
  const bool kFirst = followed.insert(decl.type).second;
  ConcatBlockShape shape{.dims = *decl.dims, .element = decl.type_name};
  const std::optional<ConcatBlockDecl> kReferenced =
      kFirst && !decl.dims_taken ? TypeReferenced(decl) : std::nullopt;
  if (kReferenced) {
    const ConcatBlockShape kInner = ShapeFollowing(*kReferenced, followed);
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
                 kFirst ? TypeParamType(type_ref_mod_, decl.type_name)
                        : nullptr) {
    static const std::vector<Expr*> kNoDims;
    const ConcatBlockShape kBound =
        ShapeFollowing({.name = decl.name,
                        .dims = &kNoDims,
                        .type_name = bound->type_name,
                        .type_ref = bound->written_type_ref,
                        .type = bound,
                        .dims_taken = false,
                        .selects = 0},
                       followed);
    shape.dims.insert(shape.dims.end(), kBound.dims.begin(), kBound.dims.end());
    shape.element = kBound.element;
  } else if (std::optional<ConcatBlockDecl> def =
                 kFirst ? SiteTypedefDecl(*decl.type) : std::nullopt) {
    const ConcatBlockShape kDef = ShapeFollowing(*def, followed);
    shape.dims.insert(shape.dims.end(), kDef.dims.begin(), kDef.dims.end());
    shape.element = kDef.element;
  }
  const std::size_t kSelected = std::min(decl.selects, shape.dims.size());
  shape.dims.erase(shape.dims.begin(),
                   shape.dims.begin() + static_cast<std::ptrdiff_t>(kSelected));
  return shape;
}

bool ElaboratorOperationRules::NamesQueueOfArrays(const Expr* receiver) const {
  std::optional<ConcatBlockDecl> decl = ReceiverDecl(receiver);
  if (!decl) return false;
  const ConcatBlockShape kShape = ShapeOfDecl(*decl);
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

static const ModuleItem* InnermostTypedef(
    const std::vector<const ModuleItem*>& typedefs, const DataType& type) {
  if (!type.scope_name.empty()) return nullptr;
  for (auto it = typedefs.rbegin(); it != typedefs.rend(); ++it) {
    if ((*it)->name == type.type_name) return *it;
  }
  return nullptr;
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::SiteTypedefDecl(
    const DataType& type) const {
  if (type.kind != DataTypeKind::kNamed) return std::nullopt;
  const ModuleItem* def = InnermostTypedef(block_typedefs_, type);
  if (def == nullptr && concat_class_ != nullptr && type.scope_name.empty()) {
    const ClassMember* own =
        ClassTypedefNamed(concat_class_, type.type_name, unit_);
    if (own != nullptr) def = own->typedef_item;
  }
  if (def == nullptr) def = TypedefOf(*unit_, ConcatSite(), type).item;
  if (def == nullptr) return std::nullopt;
  return ConcatDeclOf(def->name, def->unpacked_dims, def->typedef_type);
}

bool ElaboratorOperationRules::DeclIsUnpackedArray(
    const ConcatBlockDecl& decl) const {
  return !ShapeOfDecl(decl).dims.empty();
}

bool ElaboratorOperationRules::ReachesUnpackedArray(const Expr* target) const {
  std::optional<ConcatBlockDecl> decl = ReceiverDecl(target);
  return decl.has_value() && DeclIsUnpackedArray(*decl);
}

bool ElaboratorOperationRules::DeclSelectsArray(const Expr* sel) const {
  std::size_t selects = 0;
  std::size_t elements = 0;
  const Expr* base = sel;
  for (; base->kind == ExprKind::kSelect; base = base->base) {
    ++selects;
    if (base->index_end == nullptr) ++elements;
  }
  std::optional<ConcatBlockDecl> decl = ReceiverDecl(base);
  if (!decl.has_value()) return false;
  const std::size_t kDims = ShapeOfDecl(*decl).dims.size();
  return kDims > elements && kDims >= selects;
}

bool ElaboratorOperationRules::IsUnpackedArrayConcatTarget(
    const Expr* lhs) const {
  const bool kInModule = concat_scope_ != nullptr;
  if (lhs->kind == ExprKind::kIdentifier) {
    std::optional<ConcatBlockDecl> local =
        lhs->scope_prefix.empty() ? LocalDeclOf(lhs->text) : std::nullopt;
    if (local.has_value()) return DeclIsUnpackedArray(*local);
    if (kInModule && var_array_info_.count(lhs->text) > 0) return true;
    return ReachesUnpackedArray(lhs);
  }
  if (lhs->kind == ExprKind::kSelect)
    return (kInModule && SelectsArrayElementArray(lhs)) ||
           DeclSelectsArray(lhs);
  if (lhs->kind != ExprKind::kMemberAccess) return false;
  return (kInModule && MemberUnpackedDims(lhs) > 0) ||
         ReachesUnpackedArray(lhs);
}

}  // namespace delta
