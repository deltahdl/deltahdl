#include "elaborator/subroutine_names.h"

#include <cstddef>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/std_package.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using Items = std::vector<ModuleItem*>;

bool IsSubroutineKind(ModuleItemKind kind) {
  return kind == ModuleItemKind::kTaskDecl ||
         kind == ModuleItemKind::kFunctionDecl ||
         kind == ModuleItemKind::kDpiImport;
}

bool IsTask(const NamedCallee& callee) {
  return callee.subroutine != nullptr ? IsTaskDeclaration(callee.subroutine)
                                      : callee.built_in_task;
}

const ModuleItem* SubroutineAmong(const Items& items, std::string_view name) {
  for (const ModuleItem* item : items) {
    if (item->name == name && item->method_class.empty() &&
        IsSubroutineKind(item->kind)) {
      return item;
    }
  }
  return nullptr;
}

NamedCallee SubroutineIn(const Items* items, std::string_view name) {
  if (items == nullptr) return {};
  return {.subroutine = SubroutineAmong(*items, name)};
}

const Items* PackageItems(const CompilationUnit& unit, std::string_view name) {
  for (const PackageDecl* pkg : unit.packages) {
    if (pkg->name == name) return &pkg->items;
  }
  return nullptr;
}

const Items* ElementItems(const CompilationUnit& unit, std::string_view name) {
  for (const std::vector<ModuleDecl*>* decls :
       {&unit.modules, &unit.interfaces, &unit.programs}) {
    for (const ModuleDecl* element : *decls) {
      if (element->name == name) return &element->items;
    }
  }
  return nullptr;
}

const ModuleItem* ImportedSubroutine(const Items& items, std::string_view name,
                                     const CompilationUnit& unit) {
  for (const ModuleItem* item : items) {
    const ImportItem& spec = item->import_item;
    if (item->kind != ModuleItemKind::kImportDecl ||
        (!spec.is_wildcard && spec.item_name != name)) {
      continue;
    }
    const ModuleItem* found =
        SubroutineIn(PackageItems(unit, spec.package_name), name).subroutine;
    if (found != nullptr) return found;
  }
  return nullptr;
}

const ModuleItem* ScopeSubroutine(const Items& items, std::string_view name,
                                  const CompilationUnit& unit) {
  if (const ModuleItem* own = SubroutineAmong(items, name)) return own;
  return ImportedSubroutine(items, name, unit);
}

const ModuleItem* ItemNamed(const Items& items, std::string_view name,
                            ModuleItemKind kind) {
  for (const ModuleItem* item : items) {
    if (item->kind == kind && item->name == name) return item;
  }
  return nullptr;
}

const ModuleItem* InstanceAmong(const Items& items, std::string_view name) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kModuleInst && item->inst_name == name) {
      return item;
    }
  }
  return nullptr;
}

const DataType* PortType(const std::vector<PortDecl>* ports,
                         std::string_view name) {
  if (ports == nullptr) return nullptr;
  for (const PortDecl& port : *ports) {
    if (port.name == name) return &port.data_type;
  }
  return nullptr;
}

const ClassMember* OwnMember(const ClassDecl* cls, std::string_view name,
                             ClassMemberKind kind) {
  for (const ClassMember* member : cls->members) {
    if (member->kind == kind && member->name == name) return member;
  }
  return nullptr;
}

const ClassMember* OwnMethodOrProperty(const ClassDecl* cls,
                                       std::string_view name) {
  if (const ClassMember* method =
          OwnMember(cls, name, ClassMemberKind::kMethod)) {
    return method;
  }
  return OwnMember(cls, name, ClassMemberKind::kProperty);
}

const DataType& MemberType(const ClassMember& member) {
  return member.kind == ClassMemberKind::kMethod ? member.method->return_type
                                                 : member.data_type;
}

std::optional<NamedCallee> BuiltInCallee(std::optional<StdPackageMember> cls,
                                         std::string_view method) {
  if (!cls) return std::nullopt;
  const StdMethodPrototype* prototype = StdMethodNamed(*cls, method);
  if (prototype == nullptr) return std::nullopt;
  return NamedCallee{.built_in_task = prototype->kind == StdMethodKind::kTask};
}

void CollectLocals(const Stmt* s,
                   std::unordered_map<std::string_view, const DataType*>& vars,
                   Items& decls) {
  if (s == nullptr) return;
  if (s->kind == StmtKind::kVarDecl) {
    vars.emplace(s->var_name, &s->var_decl_type);
  }
  if (s->kind == StmtKind::kBlockItemDecl) decls.push_back(s->decl_item);
  ForEachChildStmt(s,
                   [&](const Stmt* sub) { CollectLocals(sub, vars, decls); });
}

Items ClassTypedefs(const ClassDecl& cls) {
  Items typedefs;
  for (const ClassMember* member : cls.members) {
    if (member->kind == ClassMemberKind::kTypedef) {
      typedefs.push_back(member->typedef_item);
    }
  }
  return typedefs;
}

SiteKind OutermostSiteKind(const SubroutineNameScope& scope) {
  if (!scope.sees_unit) return SiteKind::kPackage;
  return scope.items.back() == &scope.unit->cu_items ? SiteKind::kUnit
                                                     : SiteKind::kModule;
}

class TypeSites {
 public:
  TypeSites(const SubroutineNameScope& scope, const Items& locals) {
    for (const ClassDecl* enclosing : scope.classes) {
      for (const ClassDecl* cls = enclosing; cls != nullptr;
           cls = FindBaseClass(cls, scope.unit)) {
        class_typedefs_.push_back(ClassTypedefs(*cls));
      }
    }
    Open(locals);
    for (const Items& typedefs : class_typedefs_) Open(typedefs);
    for (const Items* items : scope.items) Open(*items);
    sites_.back().kind = OutermostSiteKind(scope);
    for (std::size_t i = 1; i < sites_.size(); ++i) {
      sites_[i - 1].outer = &sites_[i];
    }
  }

  const TypeSite& Innermost() const { return sites_.front(); }

 private:
  void Open(const Items& items) {
    sites_.push_back({.items = &items, .end = items.size()});
  }

  std::vector<Items> class_typedefs_;
  std::vector<TypeSite> sites_;
};

}  // namespace

SubroutineNameScope InMethodClass(SubroutineNameScope where,
                                  const ModuleItem& subroutine) {
  const ClassDecl* cls =
      subroutine.method_class.empty()
          ? nullptr
          : FindClassDecl(subroutine.method_class, where.unit);
  if (cls != nullptr) where.classes.insert(where.classes.begin(), cls);
  return where;
}

bool IsTaskDeclaration(const ModuleItem* subroutine) {
  return subroutine->kind == ModuleItemKind::kTaskDecl ||
         (subroutine->kind == ModuleItemKind::kDpiImport &&
          subroutine->dpi_is_task);
}

SubroutineNames::SubroutineNames(const SubroutineNameScope& scope,
                                 const ModuleItem* subroutine)
    : scope_(scope), unit_(*scope.unit) {
  if (subroutine == nullptr) return;
  for (const FunctionArg& arg : subroutine->func_args) {
    if (!arg.name.empty()) locals_.emplace(arg.name, &arg.data_type);
  }
  for (const Stmt* s : subroutine->func_body_stmts) AddLocals(s);
}

void SubroutineNames::AddLocals(const Stmt* s) {
  CollectLocals(s, locals_, local_decls_);
}

bool SubroutineNames::EnablesTask(const Stmt* s) const {
  if (const Expr* call = SubroutineCallOfStmt(s)) {
    return call->kind == ExprKind::kCall && IsTask(CallCallee(*call));
  }
  if (s->kind != StmtKind::kExprStmt) return false;
  return IsTask(CalleeOf(*s->expr));
}

const ModuleItem* SubroutineNames::Called(const Expr& call) const {
  return CallCallee(call).subroutine;
}

NamedCallee SubroutineNames::CallCallee(const Expr& call) const {
  if (call.lhs == nullptr) return {};
  return CalleeOf(*call.lhs);
}

NamedCallee SubroutineNames::CalleeOf(const Expr& target) const {
  if (target.kind == ExprKind::kIdentifier) {
    return target.scope_prefix == "$unit"
               ? SubroutineIn(&unit_.cu_items, target.text)
               : BareCallee(target.text);
  }
  if (target.kind != ExprKind::kMemberAccess) return {};
  if (target.is_scope_resolution) {
    return ScopedCallee(target.lhs->text, target.rhs->text);
  }
  return ReceiverCallee(ReceiverOf(*target.lhs), target.rhs->text);
}

NamedCallee SubroutineNames::BareCallee(std::string_view name) const {
  for (const ClassDecl* cls : scope_.classes) {
    if (const std::optional<NamedCallee> kGiven = ClassCallee(cls, name)) {
      return *kGiven;
    }
  }
  for (const Items* items : scope_.items) {
    if (const ModuleItem* found = ScopeSubroutine(*items, name, unit_)) {
      return {.subroutine = found};
    }
  }
  if (!scope_.sees_unit) return {};
  return {.subroutine = ScopeSubroutine(unit_.cu_items, name, unit_)};
}

NamedCallee SubroutineNames::ScopedCallee(std::string_view scope,
                                          std::string_view name) const {
  if (const Items* package = PackageItems(unit_, scope)) {
    return SubroutineIn(package, name);
  }
  return ReceiverCallee({.cls = FindClassDecl(scope, &unit_)}, name);
}

NamedCallee SubroutineNames::ReceiverCallee(const Receiver& receiver,
                                            std::string_view name) const {
  if (receiver.cls != nullptr) {
    return ClassCallee(receiver.cls, name).value_or(NamedCallee{});
  }
  if (receiver.built_in) {
    return BuiltInCallee(receiver.built_in, name).value_or(NamedCallee{});
  }
  return SubroutineIn(receiver.items, name);
}

std::optional<NamedCallee> SubroutineNames::ClassCallee(
    const ClassDecl* cls, std::string_view name) const {
  if (const ClassMember* method =
          OwnMember(cls, name, ClassMemberKind::kMethod)) {
    return NamedCallee{.subroutine = method->method};
  }
  const ClassDecl* base = FindBaseClass(cls, &unit_);
  if (base == nullptr) {
    return BuiltInCallee(StdPackageMemberNamed(cls->base_class), name);
  }
  return ClassCallee(base, name);
}

SubroutineNames::Receiver SubroutineNames::ReceiverOf(const Expr& path) const {
  if (path.kind == ExprKind::kIdentifier) {
    return path.scope_prefix == "$root"
               ? Receiver{.items = ElementItems(unit_, path.text)}
               : NamedReceiver(path);
  }
  if (path.kind == ExprKind::kCall) {
    const ModuleItem* callee = Called(path);
    return callee == nullptr ? Receiver{} : ReceiverOfType(callee->return_type);
  }
  if (path.kind != ExprKind::kMemberAccess || path.is_scope_resolution) {
    return {};
  }
  return MemberReceiver(ReceiverOf(*path.lhs), path.rhs->text);
}

SubroutineNames::Receiver SubroutineNames::NamedReceiver(
    const Expr& path) const {
  const std::string_view kName = path.text;
  const ClassDecl* own = OwnClass();
  if (kName == "this") return {.cls = own};
  if (kName == "super") {
    if (own == nullptr) return {};
    if (const ClassDecl* base = FindBaseClass(own, &unit_)) {
      return {.cls = base};
    }
    return {.built_in = StdPackageMemberNamed(own->base_class)};
  }
  const DataType* type =
      path.scope_prefix == "$unit" ? UnitVarType(kName) : HandleType(kName);
  if (type != nullptr) return ReceiverOfType(*type);
  return {.items = InstanceItems(kName)};
}

SubroutineNames::Receiver SubroutineNames::MemberReceiver(
    const Receiver& outer, std::string_view name) const {
  if (outer.cls != nullptr) {
    const ClassMember* member = MemberOf(outer.cls, name);
    return member == nullptr ? Receiver{} : ReceiverOfType(MemberType(*member));
  }
  const ModuleItem* inst =
      outer.items == nullptr ? nullptr : InstanceAmong(*outer.items, name);
  if (inst == nullptr) return {};
  return {.items = ElementItems(unit_, inst->inst_module)};
}

SubroutineNames::Receiver SubroutineNames::ReceiverOfType(
    const DataType& written) const {
  const DataType& type = *ResolvedType(written);
  if (type.kind == DataTypeKind::kVirtualInterface) {
    return {.items = ElementItems(unit_, type.type_name)};
  }
  if (type.kind != DataTypeKind::kNamed) return {};
  if (const ClassDecl* cls = ClassOfType(type)) return {.cls = cls};
  if (const std::optional<StdPackageMember> kBuiltIn =
          StdPackageMemberNamed(type.type_name)) {
    return {.built_in = kBuiltIn};
  }
  return {.items = ElementItems(unit_, type.type_name)};
}

const ClassDecl* SubroutineNames::OwnClass() const {
  return scope_.classes.empty() ? nullptr : scope_.classes.front();
}

const DataType* SubroutineNames::HandleType(std::string_view handle) const {
  if (auto it = locals_.find(handle); it != locals_.end()) return it->second;
  if (const ClassMember* member = EnclosingMember(handle)) {
    return &MemberType(*member);
  }
  if (const DataType* port = PortType(scope_.ports, handle)) return port;
  for (const Items* items : scope_.items) {
    const ModuleItem* var = ItemNamed(*items, handle, ModuleItemKind::kVarDecl);
    if (var != nullptr) return &var->data_type;
  }
  if (!scope_.sees_unit) return nullptr;
  return UnitVarType(handle);
}

const DataType* SubroutineNames::UnitVarType(std::string_view name) const {
  const ModuleItem* var =
      ItemNamed(unit_.cu_items, name, ModuleItemKind::kVarDecl);
  return var == nullptr ? nullptr : &var->data_type;
}

const ClassMember* SubroutineNames::EnclosingMember(
    std::string_view name) const {
  for (const ClassDecl* cls : scope_.classes) {
    if (const ClassMember* member = MemberOf(cls, name)) return member;
  }
  return nullptr;
}

const DataType* SubroutineNames::ResolvedType(const DataType& type) const {
  const TypeSites kSites(scope_, local_decls_);
  return ThroughTypedefsAt(unit_, {.type = &type, .site = kSites.Innermost()})
      .type;
}

const ClassDecl* SubroutineNames::ClassOfType(const DataType& type) const {
  if (!type.scope_name.empty()) {
    return FindClassInPackage(type.scope_name, type.type_name, &unit_);
  }
  return FindClassDecl(type.type_name, &unit_);
}

const ClassMember* SubroutineNames::MemberOf(const ClassDecl* cls,
                                             std::string_view name) const {
  for (; cls != nullptr; cls = FindBaseClass(cls, &unit_)) {
    if (const ClassMember* member = OwnMethodOrProperty(cls, name)) {
      return member;
    }
  }
  return nullptr;
}

const std::vector<ModuleItem*>* SubroutineNames::InstanceItems(
    std::string_view inst) const {
  for (const Items* items : scope_.items) {
    if (const ModuleItem* found = InstanceAmong(*items, inst)) {
      return ElementItems(unit_, found->inst_module);
    }
  }
  return nullptr;
}

}  // namespace delta
