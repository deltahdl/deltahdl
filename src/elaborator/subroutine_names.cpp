#include "elaborator/subroutine_names.h"

#include <algorithm>
#include <cstddef>
#include <deque>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "elaborator/aggregate_shape.h"
#include "elaborator/class_default_specialization.h"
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
  if (callee.subroutine != nullptr) return IsTaskDeclaration(callee.subroutine);
  return callee.prototype != nullptr &&
         callee.prototype->kind == StdMethodKind::kTask;
}

const StdMethodPrototype* CoverageMethodNamed(std::string_view name) {
  static const std::vector<StdFormal> kCounts{
      {.name = "covered", .by_reference = true},
      {.name = "total", .by_reference = true}};
  static const std::vector<StdMethodPrototype> kMethods{
      {"sample", StdMethodKind::kFunction, "void", {}},
      {.name = "get_coverage",
       .return_type = "real",
       .formals = kCounts,
       .all_or_none = true},
      {.name = "get_inst_coverage",
       .return_type = "real",
       .formals = kCounts,
       .all_or_none = true},
      {"set_inst_name", StdMethodKind::kFunction, "void", {{"name"}}},
      {"start", StdMethodKind::kFunction, "void", {}},
      {"stop", StdMethodKind::kFunction, "void", {}},
  };
  for (const StdMethodPrototype& method : kMethods) {
    if (method.name == name) return &method;
  }
  return nullptr;
}

DataType NamedType(std::string_view name) {
  DataType type;
  type.kind = DataTypeKind::kNamed;
  type.type_name = name;
  return type;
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

NamedCallee SubroutineIn(const Items* items, const TypeSite* site,
                         std::string_view name) {
  if (items == nullptr) return {};
  return {.subroutine = SubroutineAmong(*items, name), .site = site};
}

const ModuleDecl* ElementNamed(const CompilationUnit& unit,
                               std::string_view name) {
  for (const std::vector<ModuleDecl*>* decls :
       {&unit.modules, &unit.interfaces, &unit.programs}) {
    for (const ModuleDecl* element : *decls) {
      if (element->name == name) return element;
    }
  }
  return nullptr;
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

const Items* GenerateBlockAmong(const Items& items, std::string_view name);

const Items* BranchBlock(const ModuleItem& branch, std::string_view name) {
  for (const GenerateCaseItem& alternative : branch.gen_case_items) {
    if (alternative.label == name) return &alternative.body;
  }
  if (branch.name == name) return &branch.gen_body;
  return branch.gen_body_has_begin_end
             ? nullptr
             : GenerateBlockAmong(branch.gen_body, name);
}

const Items* GenerateBlockAmong(const Items& items, std::string_view name) {
  for (const ModuleItem* item : items) {
    if (!IsGenerateConstruct(item->kind)) continue;
    for (const ModuleItem* branch = item; branch != nullptr;
         branch = branch->gen_else) {
      if (const Items* block = BranchBlock(*branch, name)) return block;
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
  for (const ClassMemberKind kKind :
       {ClassMemberKind::kMethod, ClassMemberKind::kProperty,
        ClassMemberKind::kCovergroup}) {
    if (const ClassMember* member = OwnMember(cls, name, kKind)) return member;
  }
  return nullptr;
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
  return NamedCallee{.prototype = prototype};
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

const ClassDecl* OuterClassWithin(const ClassDecl* nested,
                                  const ClassDecl* cls) {
  const ClassDecl* outer = nullptr;
  for (const ClassMember* member : cls->members) {
    const ClassDecl* inner = member->nested_class;
    if (inner == nested) outer = cls;
    if (inner != nullptr && outer == nullptr) {
      outer = OuterClassWithin(nested, inner);
    }
  }
  return outer;
}

struct ClassHome {
  const ClassDecl* cls = nullptr;
  const Items* items = nullptr;
  SiteKind kind = SiteKind::kUnit;
};

std::vector<ClassHome> ClassHomes(const CompilationUnit& unit) {
  std::vector<ClassHome> homes;
  auto take = [&homes](const Items& items, SiteKind kind) {
    for (const ModuleItem* item : items) {
      if (item->kind == ModuleItemKind::kClassDecl) {
        homes.push_back(
            {.cls = item->class_decl, .items = &items, .kind = kind});
      }
    }
  };
  for (const PackageDecl* pkg : unit.packages) {
    take(pkg->items, SiteKind::kPackage);
  }
  for (const std::vector<ModuleDecl*>* decls :
       {&unit.modules, &unit.interfaces, &unit.programs}) {
    for (const ModuleDecl* element : *decls) {
      take(element->items, SiteKind::kModule);
    }
  }
  for (const ClassDecl* cls : unit.classes) homes.push_back({.cls = cls});
  return homes;
}

struct ClassDeclaration {
  const Items* items = nullptr;
  SiteKind kind = SiteKind::kUnit;
  const ClassDecl* outer = nullptr;
};

ClassDeclaration DeclarationOf(const ClassDecl* cls,
                               const CompilationUnit& unit) {
  ClassDeclaration found;
  for (const ClassHome& home : ClassHomes(unit)) {
    if (home.cls == cls) found = {.items = home.items, .kind = home.kind};
    if (const ClassDecl* outer = OuterClassWithin(cls, home.cls)) {
      found = {.outer = outer};
    }
  }
  return found;
}

TypeActuals UnboundTypeParams(const ClassDecl& cls) {
  DataType unknown;
  unknown.kind = DataTypeKind::kVoid;
  TypeActuals unbound;
  for (const std::string_view kName : cls.type_param_names) {
    unbound.emplace(kName, unknown);
  }
  return unbound;
}

const DataType* NearestActual(const SitedType& at, const FoundItem& def) {
  const DataType& type = *at.type;
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty()) {
    return nullptr;
  }
  for (const TypeSite* site = &at.site;
       site != nullptr && site->items != def.site.items; site = site->outer) {
    if (site->actuals == nullptr) continue;
    if (const auto kFound = site->actuals->find(type.type_name);
        kFound != site->actuals->end()) {
      return &kFound->second;
    }
  }
  return nullptr;
}

}  // namespace

SubroutineNameScope ScopeDeclaring(const ClassDecl& cls,
                                   const CompilationUnit& unit) {
  const ClassDeclaration kAt = DeclarationOf(&cls, unit);
  if (kAt.outer != nullptr) {
    SubroutineNameScope where = ScopeDeclaring(*kAt.outer, unit);
    where.classes.insert(where.classes.begin(), kAt.outer);
    return where;
  }
  if (kAt.items == nullptr) return {.unit = &unit, .items = {&unit.cu_items}};
  return {.unit = &unit,
          .items = {kAt.items},
          .sees_unit = kAt.kind != SiteKind::kPackage};
}

bool IsGenerateConstruct(ModuleItemKind kind) {
  return kind == ModuleItemKind::kGenerateIf ||
         kind == ModuleItemKind::kGenerateCase ||
         kind == ModuleItemKind::kGenerateFor;
}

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
  OpenSites();
  if (subroutine == nullptr) return;
  for (const FunctionArg& arg : subroutine->func_args) {
    if (!arg.name.empty()) locals_.emplace(arg.name, &arg.data_type);
  }
  for (const Stmt* s : subroutine->func_body_stmts) AddLocals(s);
}

void SubroutineNames::OpenSites() {
  unit_site_ = NewSite({.items = &unit_.cu_items,
                        .end = unit_.cu_items.size(),
                        .kind = SiteKind::kUnit});
  item_sites_ = ChainOf(
      scope_.items, OutermostSiteKind(scope_),
      scope_.type_actuals_class == nullptr ? scope_.type_actuals : nullptr);
  const TypeSite* outer = item_sites_.front();
  class_sites_.resize(scope_.classes.size());
  for (std::size_t i = scope_.classes.size(); i-- > 0;) {
    outer = TypedefSites(scope_.classes[i], outer);
    class_sites_[i] = outer;
  }
  sites_.push_back({.items = &local_decls_, .outer = outer});
  locals_site_ = &sites_.back();
}

void SubroutineNames::AddLocals(const Stmt* s) {
  CollectLocals(s, locals_, local_decls_);
  locals_site_->end = local_decls_.size();
}

bool SubroutineNames::EnablesTask(const Stmt* s) const {
  if (const Expr* call = SubroutineCallOfStmt(s)) {
    return call->kind == ExprKind::kCall && IsTask(Callee(*call));
  }
  if (s->kind != StmtKind::kExprStmt) return false;
  return IsTask(CalleeOf(*s->expr));
}

NamedCallee SubroutineNames::Callee(const Expr& call) const {
  if (call.lhs == nullptr) return {};
  return CalleeOf(*call.lhs);
}

NamedCallee SubroutineNames::CalleeOf(const Expr& target) const {
  if (target.kind == ExprKind::kIdentifier) {
    return target.scope_prefix == "$unit"
               ? SubroutineIn(&unit_.cu_items, unit_site_, target.text)
               : BareCallee(target.text);
  }
  if (target.kind != ExprKind::kMemberAccess) return {};
  if (target.is_scope_resolution) {
    return ReceiverCallee(ScopeOf(*target.lhs), target.rhs->text);
  }
  return ReceiverCallee(ReceiverOf(*target.lhs), target.rhs->text);
}

NamedCallee SubroutineNames::BareCallee(std::string_view name) const {
  if (const std::optional<NamedCallee> kLocal = LocalCallee(name)) {
    return *kLocal;
  }
  if (!scope_.sees_unit) return {};
  const NamedCallee kInUnit = ScopeCallee(unit_.cu_items, unit_site_, name);
  return kInUnit.subroutine != nullptr ? kInUnit : UpwardCallee(name);
}

std::optional<NamedCallee> SubroutineNames::LocalCallee(
    std::string_view name) const {
  for (const ClassDecl* cls : scope_.classes) {
    if (const std::optional<NamedCallee> kGiven =
            ClassCallee({.cls = cls}, name)) {
      return kGiven;
    }
  }
  for (std::size_t i = 0; i < scope_.items.size(); ++i) {
    const NamedCallee kFound =
        ScopeCallee(*scope_.items[i], item_sites_[i], name);
    if (kFound.subroutine != nullptr) return kFound;
  }
  return std::nullopt;
}

NamedCallee SubroutineNames::ScopeCallee(const Items& items,
                                         const TypeSite* site,
                                         std::string_view name) const {
  if (const ModuleItem* own = SubroutineAmong(items, name)) {
    return {.subroutine = own, .site = site};
  }
  return ImportedCallee(items, name);
}

NamedCallee SubroutineNames::ImportedCallee(const Items& items,
                                            std::string_view name) const {
  for (const ModuleItem* item : items) {
    const ImportItem& spec = item->import_item;
    if (item->kind != ModuleItemKind::kImportDecl ||
        (!spec.is_wildcard && spec.item_name != name)) {
      continue;
    }
    const NamedCallee kFound =
        ReceiverCallee(PackageReceiver(spec.package_name), name);
    if (kFound.subroutine != nullptr) return kFound;
  }
  return {};
}

NamedCallee SubroutineNames::UpwardCallee(std::string_view name) const {
  for (const InstanceScope& level : scope_.instance_path) {
    for (std::size_t i = 0; i < level.scopes.size(); ++i) {
      if (const ModuleItem* found = SubroutineAmong(*level.scopes[i], name)) {
        return {.subroutine = found,
                .site = ChainOf(level.scopes, SiteKind::kModule, nullptr)[i]};
      }
    }
  }
  return {};
}

NamedCallee SubroutineNames::ReceiverCallee(const Receiver& receiver,
                                            std::string_view name) const {
  if (receiver.cls != nullptr) {
    return ClassCallee(receiver, name).value_or(NamedCallee{});
  }
  if (receiver.built_in) {
    return BuiltInCallee(receiver.built_in, name).value_or(NamedCallee{});
  }
  if (receiver.coverage) return {.prototype = CoverageMethodNamed(name)};
  return SubroutineIn(receiver.items, receiver.site, name);
}

std::optional<NamedCallee> SubroutineNames::ClassCallee(
    const Receiver& at, std::string_view name) const {
  if (const ClassMember* method =
          OwnMember(at.cls, name, ClassMemberKind::kMethod)) {
    return NamedCallee{.subroutine = method->method,
                       .site = ClassSite(at.cls),
                       .bindings = at.bindings};
  }
  const Receiver kBase = BaseOf(*at.cls, at.bindings);
  if (kBase.cls == nullptr) {
    return BuiltInCallee(StdPackageMemberNamed(at.cls->base_class), name);
  }
  return ClassCallee(kBase, name);
}

SubroutineNames::Receiver SubroutineNames::ReceiverOf(const Expr& path) const {
  if (path.kind == ExprKind::kIdentifier) {
    return path.scope_prefix == "$root" ? ElementReceiver(path.text)
                                        : NamedReceiver(path);
  }
  if (path.kind == ExprKind::kCall) return CallReceiver(path);
  if (path.kind == ExprKind::kCast) return CastReceiver(path);
  if (path.kind == ExprKind::kSelect) return ReceiverOf(*path.base);
  if (path.kind == ExprKind::kTernary) return ChoiceReceiver(path);
  if (path.kind == ExprKind::kBinary) return ReceiverOf(*path.lhs);
  if (path.kind != ExprKind::kMemberAccess) return {};
  const Receiver kOuter =
      path.is_scope_resolution ? ScopeOf(*path.lhs) : ReceiverOf(*path.lhs);
  return MemberReceiver(kOuter, path.rhs->text);
}

SubroutineNames::Receiver SubroutineNames::ChoiceReceiver(
    const Expr& choice) const {
  return ReceiverOf(choice.true_expr->text == "null" ? *choice.false_expr
                                                     : *choice.true_expr);
}

SubroutineNames::Receiver SubroutineNames::CastReceiver(
    const Expr& cast) const {
  const Expr* type = cast.rhs;
  if (type != nullptr && type->kind == ExprKind::kMemberAccess) {
    return ScopeOf(*type);
  }
  return ReceiverOfType(
      Made(type == nullptr ? NamedType(cast.text) : SpecializationType(*type)),
      locals_site_);
}

SubroutineNames::Receiver SubroutineNames::CallReceiver(
    const Expr& call) const {
  const NamedCallee kCallee = Callee(call);
  if (kCallee.prototype != nullptr) {
    return {.built_in = StdPackageMemberNamed(kCallee.prototype->return_type)};
  }
  if (kCallee.subroutine == nullptr) return {};
  return ReceiverOfType(kCallee.subroutine->return_type, kCallee.site,
                        kCallee.bindings);
}

SubroutineNames::Receiver SubroutineNames::NamedReceiver(
    const Expr& path) const {
  const std::string_view kName = path.text;
  const ClassDecl* own = OwnClass();
  if (kName == "this") return {.cls = own};
  if (kName == "super") {
    if (own == nullptr) return {};
    const Receiver kBase = BaseOf(*own, nullptr);
    if (kBase.cls != nullptr) return kBase;
    return {.built_in = StdPackageMemberNamed(own->base_class)};
  }
  const Declared kHandle =
      path.scope_prefix == "$unit" ? UnitVar(kName) : HandleType(kName);
  if (kHandle.coverage) return {.coverage = true};
  if (kHandle.type != nullptr) {
    return ReceiverOfType(*kHandle.type, kHandle.site, kHandle.bindings);
  }
  return ScopeReceiver(kName);
}

SubroutineNames::Receiver SubroutineNames::ScopeReceiver(
    std::string_view name) const {
  for (std::size_t i = 0; i < scope_.items.size(); ++i) {
    const Receiver kFound = ScopeAmong(*scope_.items[i], item_sites_[i], name);
    if (kFound.items != nullptr) return kFound;
  }
  return UpwardScope(name);
}

SubroutineNames::Receiver SubroutineNames::UpwardScope(
    std::string_view name) const {
  for (const InstanceScope& level : scope_.instance_path) {
    const std::vector<const TypeSite*> kSites =
        ChainOf(level.scopes, SiteKind::kModule, nullptr);
    for (std::size_t i = 0; i < level.scopes.size(); ++i) {
      const Receiver kFound = ScopeAmong(*level.scopes[i], kSites[i], name);
      if (kFound.items != nullptr) return kFound;
    }
    if (level.element->name == name) {
      return {.items = level.scopes.back(), .site = kSites.back()};
    }
  }
  return {};
}

SubroutineNames::Receiver SubroutineNames::ScopeAmong(
    const Items& items, const TypeSite* site, std::string_view name) const {
  if (const ModuleItem* inst = InstanceAmong(items, name)) {
    return ElementReceiver(inst->inst_module);
  }
  const Items* block = GenerateBlockAmong(items, name);
  if (block == nullptr) return {};
  return {
      .items = block,
      .site = NewSite({.items = block, .end = block->size(), .outer = site})};
}

SubroutineNames::Receiver SubroutineNames::ScopeOf(const Expr& prefix) const {
  if (prefix.kind != ExprKind::kMemberAccess) return NamedScope(prefix);
  return ScopeMember(ScopeOf(*prefix.lhs), prefix.rhs->text);
}

SubroutineNames::Receiver SubroutineNames::NamedScope(
    const Expr& prefix) const {
  if (prefix.text == "$unit") {
    return {.items = &unit_.cu_items, .site = unit_site_};
  }
  const Receiver kPackage = PackageReceiver(prefix.text);
  if (kPackage.items != nullptr) return kPackage;
  if (prefix.text == "std") return {.std_package = true};
  return ReceiverOfType(
      Made(SpecializationType(prefix)),
      prefix.scope_prefix == "$unit" ? unit_site_ : locals_site_);
}

SubroutineNames::Receiver SubroutineNames::ScopeMember(
    const Receiver& outer, std::string_view name) const {
  if (outer.cls != nullptr) return ClassScopeMember(outer.cls, name);
  if (outer.std_package) return {.built_in = StdPackageMemberNamed(name)};
  if (outer.coverage) return outer;
  if (outer.items == nullptr) return {};
  return ReceiverOfType(Made(NamedType(name)), outer.site);
}

SubroutineNames::Receiver SubroutineNames::ClassScopeMember(
    const ClassDecl* cls, std::string_view name) const {
  for (const ClassDecl* c = cls; c != nullptr; c = FindBaseClass(c, &unit_)) {
    if (const ClassDecl* nested = FindNestedClass(c, name)) {
      return {.cls = nested};
    }
    if (const ClassMember* member =
            OwnMember(c, name, ClassMemberKind::kTypedef)) {
      return ReceiverOfType(member->typedef_item->typedef_type, ClassSite(c));
    }
  }
  return {};
}

SubroutineNames::Receiver SubroutineNames::PackageReceiver(
    std::string_view name) const {
  for (const PackageDecl* pkg : unit_.packages) {
    if (pkg->name != name) continue;
    return {.items = &pkg->items,
            .site = NewSite({.items = &pkg->items,
                             .end = pkg->items.size(),
                             .kind = SiteKind::kPackage})};
  }
  return {};
}

SubroutineNames::Receiver SubroutineNames::ElementReceiver(
    std::string_view name) const {
  const ModuleDecl* element = ElementNamed(unit_, name);
  if (element == nullptr) return {};
  return {.items = &element->items,
          .site = NewSite(
              {.items = &element->items, .end = element->items.size()})};
}

SubroutineNames::Receiver SubroutineNames::MemberReceiver(
    const Receiver& outer, std::string_view name) const {
  if (outer.cls != nullptr) return ClassMemberReceiver(outer, name);
  if (outer.aggregate != nullptr) return AggregateMember(outer, name);
  if (outer.coverage) return outer;
  if (outer.items == nullptr) return {};
  const ModuleItem* var =
      ItemNamed(*outer.items, name, ModuleItemKind::kVarDecl);
  if (var != nullptr) return ReceiverOfType(var->data_type, outer.site);
  return ScopeAmong(*outer.items, outer.site, name);
}

SubroutineNames::Receiver SubroutineNames::ClassMemberReceiver(
    const Receiver& outer, std::string_view name) const {
  const FoundMember kMember = MemberOf(outer, name);
  if (kMember.member == nullptr) return {};
  if (kMember.member->kind == ClassMemberKind::kCovergroup) {
    return {.coverage = true};
  }
  return ReceiverOfType(MemberType(*kMember.member), ClassSite(kMember.owner),
                        kMember.bindings);
}

SubroutineNames::Receiver SubroutineNames::AggregateMember(
    const Receiver& outer, std::string_view name) const {
  const std::vector<StructMember>& members = outer.aggregate->struct_members;
  const auto kFound = std::ranges::find(members, name, &StructMember::name);
  if (kFound == members.end()) return {};
  return ReceiverOfType(Made(MemberWrittenType(*kFound)), outer.site);
}

SubroutineNames::Receiver SubroutineNames::ReceiverOfType(
    const DataType& written, const TypeSite* site,
    const TypeActuals* bound) const {
  const SitedType kResolved = Resolved(written, *site, bound);
  const DataType& type = *kResolved.type;
  if (type.kind == DataTypeKind::kStruct || type.kind == DataTypeKind::kUnion) {
    return {.site = NewSite(kResolved.site), .aggregate = &type};
  }
  if (type.kind == DataTypeKind::kVirtualInterface) {
    return ElementReceiver(type.type_name);
  }
  if (type.kind != DataTypeKind::kNamed) return {};
  return NamedTypeReceiver(type, kResolved.site);
}

SubroutineNames::Receiver SubroutineNames::NamedTypeReceiver(
    const DataType& type, const TypeSite& site) const {
  if (const ClassDecl* cls = ClassOfType(type, site)) {
    return {.cls = cls, .bindings = BindingsOf(*cls, type.type_params, site)};
  }
  if (NamedItemOf(unit_, site, type, ModuleItemKind::kCovergroupDecl).item !=
      nullptr) {
    return {.coverage = true};
  }
  if (const std::optional<StdPackageMember> kBuiltIn =
          StdPackageMemberNamed(type.type_name)) {
    return {.built_in = kBuiltIn};
  }
  return ElementReceiver(type.type_name);
}

SitedType SubroutineNames::Resolved(const DataType& written,
                                    const TypeSite& site,
                                    const TypeActuals* bound) const {
  SitedType at{.type = &written, .site = site};
  if (bound != nullptr) at.site.actuals = bound;
  bool substituted = false;
  for (FoundItem def = TypedefOf(unit_, at.site, written);;
       def = TypedefOf(unit_, at.site, *at.type)) {
    const DataType* actual = substituted ? nullptr : NearestActual(at, def);
    if (actual != nullptr) {
      at.type = actual;
      substituted = true;
      continue;
    }
    if (def.item == nullptr) return at;
    at = {.type = &def.item->typedef_type, .site = def.site};
  }
}

const TypeActuals* SubroutineNames::BindingsOf(
    const ClassDecl& cls, const std::vector<DataType>& args,
    const TypeSite& site) const {
  if (cls.type_param_names.empty()) return nullptr;
  std::vector<DataType> written = args;
  for (DataType& arg : written) {
    const std::string_view kName = arg.param_arg_name;
    arg = DataType(*Resolved(arg, site, nullptr).type);
    arg.param_arg_name = kName;
  }
  return &bindings_.emplace_back(ClassTypeActuals(cls, written));
}

SubroutineNames::Receiver SubroutineNames::BaseOf(
    const ClassDecl& cls, const TypeActuals* bindings) const {
  const ClassDecl* base = FindBaseClass(&cls, &unit_);
  if (base == nullptr) return {};
  const TypeSite* header = NewSite(
      {.items = &no_items_,
       .outer = DeclaringSite(&cls),
       .actuals = bindings != nullptr ? bindings : AttachedActuals(&cls)});
  return {.cls = base,
          .bindings = BindingsOf(*base, cls.base_class_type_params, *header)};
}

const TypeActuals* SubroutineNames::AttachedActuals(
    const ClassDecl* cls) const {
  if (cls == scope_.type_actuals_class) return scope_.type_actuals;
  if (cls->type_param_names.empty()) return nullptr;
  return &bindings_.emplace_back(UnboundTypeParams(*cls));
}

const DataType& SubroutineNames::Made(DataType type) const {
  return made_types_.emplace_back(std::move(type));
}

const ClassDecl* SubroutineNames::OwnClass() const {
  return scope_.classes.empty() ? nullptr : scope_.classes.front();
}

SubroutineNames::Declared SubroutineNames::HandleType(
    std::string_view handle) const {
  if (auto it = locals_.find(handle); it != locals_.end()) {
    return {.type = it->second, .site = locals_site_};
  }
  if (const Declared kMember = EnclosingMember(handle);
      kMember.type != nullptr) {
    return kMember;
  }
  if (const DataType* port = PortType(scope_.ports, handle)) {
    return {.type = port, .site = item_sites_.back()};
  }
  for (std::size_t i = 0; i < scope_.items.size(); ++i) {
    const ModuleItem* var =
        ItemNamed(*scope_.items[i], handle, ModuleItemKind::kVarDecl);
    if (var != nullptr) {
      return {.type = &var->data_type, .site = item_sites_[i]};
    }
  }
  if (!scope_.sees_unit) return {};
  return UnitVar(handle);
}

SubroutineNames::Declared SubroutineNames::UnitVar(
    std::string_view name) const {
  const ModuleItem* var =
      ItemNamed(unit_.cu_items, name, ModuleItemKind::kVarDecl);
  if (var == nullptr) return {};
  return {.type = &var->data_type, .site = unit_site_};
}

SubroutineNames::Declared SubroutineNames::EnclosingMember(
    std::string_view name) const {
  for (const ClassDecl* cls : scope_.classes) {
    const FoundMember kFound = MemberOf({.cls = cls}, name);
    if (kFound.member != nullptr) {
      return {.type = &MemberType(*kFound.member),
              .site = ClassSite(kFound.owner),
              .coverage = kFound.member->kind == ClassMemberKind::kCovergroup,
              .bindings = kFound.bindings};
    }
  }
  return {};
}

const ClassDecl* SubroutineNames::ClassOfType(const DataType& type,
                                              const TypeSite& site) const {
  if (type.scope_name.empty()) return ClassNamed(type.type_name, site);
  return ClassOfDeclaredType(type, scope_.classes, &unit_);
}

const ClassDecl* SubroutineNames::ClassNamed(std::string_view name,
                                             const TypeSite& site) const {
  if (const ClassDecl* visible = ClassIn(unit_, site, name)) return visible;
  for (const ClassDecl* enclosing : scope_.classes) {
    if (const ClassDecl* nested =
            NestedClassInHierarchy(enclosing, name, &unit_)) {
      return nested;
    }
  }
  return FindClassDecl(name, &unit_);
}

SubroutineNames::FoundMember SubroutineNames::MemberOf(
    Receiver at, std::string_view name) const {
  for (; at.cls != nullptr; at = BaseOf(*at.cls, at.bindings)) {
    if (const ClassMember* member = OwnMethodOrProperty(at.cls, name)) {
      return {.member = member, .owner = at.cls, .bindings = at.bindings};
    }
  }
  return {};
}

const TypeSite* SubroutineNames::ClassSite(const ClassDecl* cls) const {
  for (std::size_t i = 0; i < scope_.classes.size(); ++i) {
    if (scope_.classes[i] == cls) return class_sites_[i];
  }
  return TypedefSites(cls, DeclaringSite(cls));
}

const TypeSite* SubroutineNames::DeclaringSite(const ClassDecl* cls) const {
  const ClassDeclaration kAt = DeclarationOf(cls, unit_);
  if (kAt.outer != nullptr) return ClassSite(kAt.outer);
  if (kAt.items == nullptr) return unit_site_;
  return NewSite(
      {.items = kAt.items, .end = kAt.items->size(), .kind = kAt.kind});
}

const TypeSite* SubroutineNames::TypedefSites(const ClassDecl* cls,
                                              const TypeSite* outer) const {
  std::vector<const ClassDecl*> lineage;
  for (; cls != nullptr; cls = FindBaseClass(cls, &unit_)) {
    lineage.push_back(cls);
  }
  for (auto it = lineage.rbegin(); it != lineage.rend(); ++it) {
    const Items& typedefs = typedef_lists_.emplace_back(ClassTypedefs(**it));
    outer = NewSite({.items = &typedefs,
                     .end = typedefs.size(),
                     .outer = outer,
                     .actuals = AttachedActuals(*it)});
  }
  return outer;
}

std::vector<const TypeSite*> SubroutineNames::ChainOf(
    const std::vector<const Items*>& scopes, SiteKind outermost,
    const TypeActuals* actuals) const {
  std::vector<const TypeSite*> chain(scopes.size());
  const TypeSite* outer = nullptr;
  SiteKind kind = outermost;
  for (std::size_t i = scopes.size(); i-- > 0;) {
    outer = NewSite({.items = scopes[i],
                     .end = scopes[i]->size(),
                     .kind = kind,
                     .outer = outer,
                     .actuals = std::exchange(actuals, nullptr)});
    chain[i] = outer;
    kind = SiteKind::kModule;
  }
  return chain;
}

const TypeSite* SubroutineNames::NewSite(const TypeSite& site) const {
  return &sites_.emplace_back(site);
}

}  // namespace delta
