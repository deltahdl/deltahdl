#include "elaborator/subroutine_names.h"

#include <optional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/std_package.h"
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

// What a class member of a name gives a call: its method, or nothing when the
// name is a property's.
NamedCallee MemberCallee(const ClassMember* member) {
  return {.subroutine = member->kind == ClassMemberKind::kMethod
                            ? member->method
                            : nullptr};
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
    const Items* package = PackageItems(unit, spec.package_name);
    const ModuleItem* found =
        package == nullptr ? nullptr : SubroutineAmong(*package, name);
    if (found != nullptr) return found;
  }
  return nullptr;
}

// The subroutine a scope gives a name: its own declaration, or else one it
// imports from a package.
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

// The type of the port of the given name, when the scope has ports.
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

// A method of a built-in class of the std package (§9.7, §15), or nothing
// when the class declares no method of the name.
std::optional<NamedCallee> BuiltInCallee(std::optional<StdPackageMember> cls,
                                         std::string_view method) {
  if (!cls) return std::nullopt;
  const StdMethodPrototype* prototype = StdMethodNamed(*cls, method);
  if (prototype == nullptr) return std::nullopt;
  return NamedCallee{.built_in_task = prototype->kind == StdMethodKind::kTask};
}

void CollectLocals(const Stmt* s,
                   std::unordered_map<std::string_view, const DataType*>& out) {
  if (s == nullptr) return;
  if (s->kind == StmtKind::kVarDecl && !s->var_name.empty()) {
    out.emplace(s->var_name, &s->var_decl_type);
  }
  ForEachChildStmt(s, [&](const Stmt* sub) { CollectLocals(sub, out); });
}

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

void SubroutineNames::AddLocals(const Stmt* s) { CollectLocals(s, locals_); }

bool SubroutineNames::EnablesTask(const Stmt* s) const {
  if (const Expr* call = SubroutineCallOfStmt(s)) {
    return call->kind == ExprKind::kCall && IsTask(CallCallee(*call));
  }
  if (s->kind != StmtKind::kExprStmt || s->expr == nullptr) return false;
  return IsTask(CalleeOf(*s->expr));
}

const ModuleItem* SubroutineNames::Called(const Expr& call) const {
  return CallCallee(call).subroutine;
}

// A call without a name expression, such as new, names no subroutine.
NamedCallee SubroutineNames::CallCallee(const Expr& call) const {
  if (call.lhs == nullptr) return {};
  return CalleeOf(*call.lhs);
}

NamedCallee SubroutineNames::CalleeOf(const Expr& target) const {
  if (target.kind == ExprKind::kIdentifier) return BareCallee(target.text);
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
  if (scope == "$unit") return SubroutineIn(&unit_.cu_items, name);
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

// The method a class gives a name, its own or the nearest base's. A class at
// the root of its chain may extend a built-in class. A property of the name
// hides any method of an enclosing scope too.
std::optional<NamedCallee> SubroutineNames::ClassCallee(
    const ClassDecl* cls, std::string_view name) const {
  while (cls != nullptr) {
    if (const ClassMember* member = OwnMethodOrProperty(cls, name)) {
      return MemberCallee(member);
    }
    const ClassDecl* base = FindBaseClass(cls, &unit_);
    if (base == nullptr) {
      return BuiltInCallee(StdPackageMemberNamed(cls->base_class), name);
    }
    cls = base;
  }
  return std::nullopt;
}

SubroutineNames::Receiver SubroutineNames::ReceiverOf(const Expr& path) const {
  if (path.kind == ExprKind::kIdentifier) return NamedReceiver(path.text);
  if (path.kind != ExprKind::kMemberAccess || path.is_scope_resolution) {
    return {};
  }
  return MemberReceiver(ReceiverOf(*path.lhs), path.rhs->text);
}

SubroutineNames::Receiver SubroutineNames::NamedReceiver(
    std::string_view name) const {
  const ClassDecl* own = OwnClass();
  if (name == "this") return {.cls = own};
  if (name == "super") {
    if (own == nullptr) return {};
    if (const ClassDecl* base = FindBaseClass(own, &unit_)) {
      return {.cls = base};
    }
    return {.built_in = StdPackageMemberNamed(own->base_class)};
  }
  if (const DataType* type = HandleType(name)) return ReceiverOfType(*type);
  return {.items = InstanceItems(name)};
}

SubroutineNames::Receiver SubroutineNames::MemberReceiver(
    const Receiver& outer, std::string_view name) const {
  if (outer.cls != nullptr) {
    const ClassMember* member = MemberOf(outer.cls, name);
    if (member == nullptr || member->kind != ClassMemberKind::kProperty) {
      return {};
    }
    return ReceiverOfType(member->data_type);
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

// The declared type of what a name before a dot refers to: a local or
// formal, a property of an enclosing class or its bases, a port, or a
// variable of an enclosing scope or the unit; nothing when the nearest
// member of the name is a method.
const DataType* SubroutineNames::HandleType(std::string_view handle) const {
  if (auto it = locals_.find(handle); it != locals_.end()) return it->second;
  if (const ClassMember* member = EnclosingMember(handle)) {
    return member->kind == ClassMemberKind::kProperty ? &member->data_type
                                                      : nullptr;
  }
  if (const DataType* port = PortType(scope_.ports, handle)) return port;
  for (const Items* items : scope_.items) {
    const ModuleItem* var = ItemNamed(*items, handle, ModuleItemKind::kVarDecl);
    if (var != nullptr) return &var->data_type;
  }
  if (!scope_.sees_unit) return nullptr;
  const ModuleItem* var =
      ItemNamed(unit_.cu_items, handle, ModuleItemKind::kVarDecl);
  return var == nullptr ? nullptr : &var->data_type;
}

// The member the nearest enclosing class declaring the name, or a base of
// it, gives a name.
const ClassMember* SubroutineNames::EnclosingMember(
    std::string_view name) const {
  for (const ClassDecl* cls : scope_.classes) {
    if (const ClassMember* member = MemberOf(cls, name)) return member;
  }
  return nullptr;
}

// Follows a type written through a typedef to the type the typedef names.
const DataType* SubroutineNames::ResolvedType(const DataType& type) const {
  const DataType* resolved = &type;
  for (int hops = 0; hops < 16; ++hops) {
    if (resolved->kind != DataTypeKind::kNamed ||
        ClassOfType(*resolved) != nullptr) {
      break;
    }
    const ModuleItem* def = TypedefNamed(*resolved);
    if (def == nullptr) break;
    resolved = &def->typedef_type;
  }
  return resolved;
}

// The typedef a named type refers to: one of the package its scope names, or
// else the nearest one of the enclosing class, the enclosing scopes and the
// unit.
const ModuleItem* SubroutineNames::TypedefNamed(const DataType& type) const {
  if (!type.scope_name.empty()) {
    const Items* package = PackageItems(unit_, type.scope_name);
    return package == nullptr
               ? nullptr
               : ItemNamed(*package, type.type_name, ModuleItemKind::kTypedef);
  }
  for (const ClassDecl* enclosing : scope_.classes) {
    for (const ClassDecl* cls = enclosing; cls != nullptr;
         cls = FindBaseClass(cls, &unit_)) {
      const ClassMember* member =
          OwnMember(cls, type.type_name, ClassMemberKind::kTypedef);
      if (member != nullptr) return member->typedef_item;
    }
  }
  for (const Items* items : scope_.items) {
    const ModuleItem* def =
        ItemNamed(*items, type.type_name, ModuleItemKind::kTypedef);
    if (def != nullptr) return def;
  }
  if (!scope_.sees_unit) return nullptr;
  return ItemNamed(unit_.cu_items, type.type_name, ModuleItemKind::kTypedef);
}

const ClassDecl* SubroutineNames::ClassOfType(const DataType& type) const {
  if (!type.scope_name.empty()) {
    return FindClassInPackage(type.scope_name, type.type_name, &unit_);
  }
  return FindClassDecl(type.type_name, &unit_);
}

// The method or property a class, or the nearest base declaring the name,
// gives a name.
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
