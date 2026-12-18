#include <algorithm>
#include <cstddef>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/attached_call_target.h"
#include "elaborator/design_name_lookup.h"
#include "elaborator/elaborator_data.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/elaborator_validate_operations.h"
#include "elaborator/net_data_type.h"
#include "elaborator/queue_dim.h"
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

bool ElaboratorOperationRules::DeclaresQueueOfArrays(
    const std::vector<Expr*>& dims, std::string_view type_name) const {
  if (!dims.empty()) return QueueOfArraysDims(dims, type_name);
  auto whole = td_array_dims_.find(type_name);
  if (whole == td_array_dims_.end()) return false;
  auto base = typedefs_.find(type_name);
  return QueueOfArraysDims(whole->second, base == typedefs_.end()
                                              ? std::string_view{}
                                              : base->second.type_name);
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

static std::optional<ConcatBlockDecl> VarDeclIn(
    const std::vector<ModuleItem*>& items, std::string_view name) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl && item->name == name)
      return ConcatBlockDecl{.name = item->name,
                             .dims = &item->unpacked_dims,
                             .type_name = item->data_type.type_name};
  }
  return std::nullopt;
}

static std::optional<ConcatBlockDecl> PortOrVarIn(const ModuleDecl& decl,
                                                  std::string_view name) {
  if (auto var = VarDeclIn(decl.items, name)) return var;
  for (const PortDecl& port : decl.ports) {
    if (port.name == name)
      return ConcatBlockDecl{.name = port.name,
                             .dims = &port.unpacked_dims,
                             .type_name = port.data_type.type_name};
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
        return ConcatBlockDecl{.name = m->name,
                               .dims = &m->unpacked_dims,
                               .type_name = m->data_type.type_name};
    }
  }
  return std::nullopt;
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::ClassPropertyDecl(
    std::string_view cls_name, std::string_view name) const {
  const TypeSite kScope{.items = &concat_scope_->items,
                        .end = concat_scope_->items.size(),
                        .kind = SiteKind::kModule,
                        .outer = nullptr,
                        .actuals = nullptr};
  return PropertyDeclIn(ClassIn(*unit_, kScope, cls_name), name, unit_);
}

std::optional<ConcatBlockDecl> ElaboratorOperationRules::StructMemberDecl(
    std::string_view root, std::string_view member) const {
  auto st = concat_target_types_.find(root);
  if (st == concat_target_types_.end()) return std::nullopt;
  const std::vector<StructMember>* members =
      StructMembersOf(*st->second, typedefs_);
  if (members == nullptr) return std::nullopt;
  for (const StructMember& m : *members) {
    if (m.name == member)
      return ConcatBlockDecl{
          .name = m.name, .dims = &m.unpacked_dims, .type_name = m.type_name};
  }
  return std::nullopt;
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

std::optional<ConcatBlockDecl> ElaboratorOperationRules::MemberQueueDecl(
    const Expr* access) const {
  const Expr* root = access->lhs;
  while (root->kind == ExprKind::kSelect) root = root->base;
  if (root->kind == ExprKind::kIdentifier) {
    const std::string_view kRoot = root->text;
    const std::string_view kMember = access->rhs->text;
    if (access->is_scope_resolution) {
      if (auto in_package = PackageVar(*unit_, kRoot, kMember))
        return in_package;
      return ClassPropertyDecl(kRoot, kMember);
    }
    if (auto member = StructMemberDecl(kRoot, kMember)) return member;
    auto cls = class_var_types_.find(kRoot);
    if (cls != class_var_types_.end())
      return ClassPropertyDecl(cls->second, kMember);
  }
  std::vector<std::string_view> path;
  const ModuleDecl* decl = InstanceScopeOf(access, path);
  if (decl == nullptr) return std::nullopt;
  return PortOrVarIn(*decl, path.back());
}

bool ElaboratorOperationRules::NamesQueueOfArrays(const Expr* receiver) const {
  std::optional<ConcatBlockDecl> decl;
  if (receiver->kind == ExprKind::kIdentifier) {
    decl = receiver->scope_prefix == "$unit"
               ? VarDeclIn(unit_->cu_items, receiver->text)
               : NamedQueueDecl(receiver->text);
  } else if (receiver->kind == ExprKind::kMemberAccess) {
    decl = MemberQueueDecl(receiver);
  }
  return decl.has_value() &&
         DeclaresQueueOfArrays(*decl->dims, decl->type_name);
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
    block_decls_.push_back({.name = s->var_name,
                            .dims = &s->var_unpacked_dims,
                            .type_name = s->var_decl_type.type_name});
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
      block_decls_.push_back({.name = arg.name,
                              .dims = &arg.unpacked_dims,
                              .type_name = arg.data_type.type_name});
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
