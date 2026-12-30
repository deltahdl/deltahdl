#include "elaborator/own_type_names.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "common/type_name_marks.h"
#include "elaborator/class_specialization_walk.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/type_names_in_expr.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "parser/constraint_exprs.h"
#include "parser/member_type.h"

namespace delta {

namespace {

class OwnTypeUses : public ScopedWalk {
 public:
  OwnTypeUses(OwnTypeNames& names, ValueScopes& scopes, TypeNameWalk& walk)
      : ScopedWalk(scopes), names_(names), walk_(walk) {}

 private:
  void VisitExpr(const Expr& e, const NameScope& scope) override {
    auto& name = const_cast<Expr&>(e);
    KeepPartsNamedIn(e, parts_);
    if (parts_.contains(&e)) return;
    if (e.has_param_spec) NameArguments(name, scope);
    if (NamesAType(e)) {
      DataType named = TypeNamedByExpr(e);
      const NameScope& from = TakeLocal(named) ? *CallerOf(&scope) : scope;
      Rename(name, OwnNameOf(named, UsedAt(e), from));
    }
    NameIn(name.scope_prefix, UsedAt(e), scope);
  }

  void VisitType(const DataType& type, SourceLoc loc,
                 const NameScope& scope) override {
    NameIn(const_cast<DataType&>(type), loc, scope);
    WalkExpr(type.enum_base_name_dim_left, scope);
    WalkExpr(type.enum_base_name_dim_right, scope);
    for (const EnumMember& member : type.enum_members)
      WalkExpr(member.value, scope);
  }

  void VisitModule(const ModuleDecl& decl, const NameScope& scope) override {
    for (const PortDecl& object : decl.port_expr_objects) {
      WalkType(object.data_type, object.loc, scope);
      for (const Expr* dim : object.unpacked_dims) WalkExpr(dim, scope);
    }
  }

  void VisitItem(const ModuleItem& item, const NameScope& scope) override {
    if (item.nettype_resolve_scope != nullptr)
      VisitType(*item.nettype_resolve_scope, item.loc, scope);
    const bool kNamesAnItem = item.kind == ModuleItemKind::kImportDecl ||
                              item.kind == ModuleItemKind::kExportDecl;
    if (!kNamesAnItem || item.import_item.is_wildcard) return;
    ImportItem& named = const_cast<ModuleItem&>(item).import_item;
    const ValueSymbol* found = Scopes().FindHere(
        named.item_name, Scopes().PackageScope(named.package_name));
    if (found != nullptr) Rename(named.item_name, names_.Of(*found));
  }

  void VisitClass(const ClassDecl& cls, const NameScope& scope) override {
    auto& decl = const_cast<ClassDecl&>(cls);
    const NameScope kHeader = HeaderScopeOf(cls, scope);
    const SourceLoc kLoc = cls.range.start;
    NameArguments(TypeNamed(cls.base_class_scope, cls.base_class),
                  decl.base_class_type_params, kHeader);
    NameArguments(TypeNamed({}, cls.base_class_scope),
                  decl.base_class_scope_type_params, kHeader);
    for (auto* refs : {&decl.extends_interfaces, &decl.implements_types}) {
      for (InterfaceRef& ref : *refs) {
        NameArguments(TypeNamed(ref.scope, ref.name), ref.type_params, kHeader);
        NameIn(ref.scope, ref.name, kLoc, scope);
      }
    }
    NameIn(decl.base_class_scope, decl.base_class, kLoc, scope);
  }

  void VisitConstraints(const ClassMember& block,
                        const NameScope& scope) override {
    ForEachConstraintExpr(block, [&](const Expr* e) { WalkExpr(e, scope); });
  }

  static bool TakeLocal(DataType& named) {
    std::vector<std::string_view>& outer = named.outer_scope_names;
    std::string_view& first = outer.empty() ? named.scope_name : outer.front();
    if (first != "local") return false;
    if (outer.empty()) {
      first = {};
    } else {
      outer.erase(outer.begin());
    }
    return true;
  }

  static void StepOut(DataType& named) {
    std::vector<std::string_view>& outer = named.outer_scope_names;
    named.type_name = named.scope_name;
    named.type_params.clear();
    named.scope_name = outer.empty() ? std::string_view{} : outer.back();
    if (!outer.empty()) outer.pop_back();
  }

  static bool NamesAType(const Expr& e) {
    return e.kind == ExprKind::kIdentifier ||
           (e.kind == ExprKind::kMemberAccess && e.is_scope_resolution) ||
           (e.kind == ExprKind::kCast && !e.text.empty());
  }

  static void Rename(std::string_view& name, std::string_view own) {
    if (!own.empty()) name = own;
  }

  static void Rename(Expr& name, std::string_view own) {
    if (own.empty()) return;
    Expr& last = name.kind == ExprKind::kMemberAccess ? *name.rhs : name;
    if (last.kind == ExprKind::kIdentifier) last.written_name = last.text;
    last.text = own;
  }

  void NameIn(std::string_view& name, SourceLoc loc, const NameScope& scope) {
    Rename(name, OwnNameOf(TypeNamed({}, name), loc, scope));
  }

  void NameIn(std::string_view& prefix, std::string_view& name, SourceLoc loc,
              const NameScope& scope) {
    Rename(name, OwnNameOf(TypeNamed(prefix, name), loc, scope));
    NameIn(prefix, loc, scope);
  }

  template <typename Named>
  void NamePath(Named& named, DataType written, SourceLoc loc,
                const NameScope& scope) {
    std::vector<std::string_view>& outer = written.outer_scope_names;
    Rename(named.type_name, OwnNameOf(written, loc, scope));
    while (!written.scope_name.empty()) {
      std::string_view& step = outer.size() == named.outer_scope_names.size()
                                   ? named.scope_name
                                   : named.outer_scope_names[outer.size()];
      StepOut(written);
      Rename(step, OwnNameOf(written, loc, scope));
    }
  }

  template <typename Named>
  void NameNamed(Named& named, const DataType& written, SourceLoc loc,
                 const NameScope& scope) {
    for (DataType& specialized : named.specialized_scopes)
      NameArguments(specialized, specialized.type_params, scope);
    const bool kOfTheScope = written.scope_param_assignment_written &&
                             !written.param_assignment_written;
    NameArguments(kOfTheScope ? written.specialized_scopes.back() : written,
                  named.type_params, scope);
    NamePath(named, written, loc, scope);
  }

  void NameIn(DataType& type, SourceLoc loc, const NameScope& scope) {
    if (type.kind == DataTypeKind::kNamed)
      NameNamed(type, DataType(type), loc, scope);
    NameIn(type.enum_base_name, loc, scope);
    for (StructMember& member : type.struct_members) NameIn(member, loc, scope);
  }

  void NameIn(StructMember& member, SourceLoc loc, const NameScope& scope) {
    WalkTypes(member.type_params, loc, scope);
    for (const DataType& specialized : member.specialized_scopes)
      WalkTypes(specialized.type_params, loc, scope);
    if (member.nested_type != nullptr) {
      VisitType(*member.nested_type, loc, scope);
    } else if (member.type_kind == DataTypeKind::kNamed) {
      NameNamed(member, TypeOfMember(member), loc, scope);
    }
  }

  void NameArguments(Expr& name, const NameScope& scope) {
    DataType named = TypeNamedByExpr(name);
    named.type_params.clear();
    const ClassDecl* cls = Scopes().ClassDeclaredAs(named, scope);
    for (std::string_view& given : name.arg_names) NameArgument(cls, given);
  }

  void NameArguments(const DataType& named, std::vector<DataType>& given,
                     const NameScope& scope) {
    if (given.empty()) return;
    const ClassDecl* cls = Scopes().ClassDeclaredAs(named, scope);
    for (DataType& type : given) NameArgument(cls, type.param_arg_name);
  }

  void NameArgument(const ClassDecl* cls, std::string_view& name) const {
    if (cls != nullptr) Rename(name, names_.Of(*cls, name));
  }

  std::string_view OwnNameOf(const DataType& type, SourceLoc loc,
                             const NameScope& scope) {
    if (!names_.GivenFor(type.type_name)) return {};
    const bool kInHeader = type.scope_name.empty() && IsInHeader(scope, loc);
    if (kInHeader && SeesParameter(*scope.cls, type.type_name, loc))
      return names_.Of(*scope.cls, type.type_name);
    const TypeDefinition kWriter{.type = nullptr,
                                 .name = {},
                                 .loc = loc,
                                 .scope = kInHeader ? scope.outer : &scope,
                                 .order = kPlacedByText,
                                 .item = nullptr,
                                 .is_parameter = false};
    const NamedType kNamed = walk_.NamedIn(type, kWriter);
    const TypeDefinition* definition =
        kNamed.later != nullptr && type.scope_name.empty() &&
                !Scopes().DeclaresPackage(type.type_name)
            ? kNamed.later
            : kNamed.definition;
    if (definition != nullptr && definition->item != nullptr)
      return names_.Of(definition->type);
    if (kNamed.scope == nullptr)
      return LeadsThroughType(type, kWriter) ? names_.OfAnyClass(type.type_name)
                                             : std::string_view{};
    return kNamed.scope->cls == nullptr
               ? std::string_view{}
               : names_.Of(*kNamed.scope->cls, type.type_name);
  }

  bool LeadsThroughType(DataType path, const TypeDefinition& writer) {
    while (!path.scope_name.empty()) {
      StepOut(path);
      const NamedType kNamed = walk_.NamedIn(path, writer);
      if (kNamed.definition != nullptr || kNamed.is_class) return true;
    }
    return false;
  }

  static bool IsInHeader(const NameScope& scope, SourceLoc loc) {
    const ClassDecl* cls = scope.cls;
    return cls != nullptr && (cls->members.empty() ||
                              PrecedesInText(loc, cls->members.front()->loc));
  }

  static bool SeesParameter(const ClassDecl& cls, std::string_view name,
                            SourceLoc loc) {
    if (!cls.type_param_names.contains(name)) return false;
    const auto kParameter = std::ranges::find(
        cls.params, name, &std::pair<std::string_view, Expr*>::first);
    const auto kIndex =
        static_cast<std::size_t>(kParameter - cls.params.begin());
    return !PrecedesInText(cls.range.start, loc) ||
           PrecedesInText(cls.param_port_locs[kIndex], loc);
  }

  OwnTypeNames& names_;
  TypeNameWalk& walk_;
  std::unordered_set<const Expr*> parts_;
};

void Replace(std::unordered_set<std::string_view>& names, std::string_view name,
             std::string_view own) {
  if (names.erase(name) != 0) names.insert(own);
}

void Replace(std::unordered_map<std::string_view, DataTypeKind>& restrictions,
             std::string_view name, std::string_view own) {
  auto restriction = restrictions.extract(name);
  if (restriction.empty()) return;
  restriction.key() = own;
  restrictions.insert(std::move(restriction));
}

}  // namespace

std::string_view OwnTypeNames::Next(std::string_view name) {
  names_.insert(name);
  return *arena_.Create<std::string>(
      std::format("{}{}{}", name, kOwnNameMark, count_++));
}

void OwnTypeNames::Give(const ClassDecl& cls, std::string_view name) {
  own_.emplace(std::pair{&cls, name}, Next(name));
}

void OwnTypeNames::Give(const TypeDefinition& definition) {
  std::string_view& shared = shared_[definition.name];
  if (shared.empty()) shared = Next(definition.name);
  typedefs_.emplace(definition.type, shared);
}

void OwnTypeNames::KeepIn(const NameScope& members) {
  for (const auto& [kName, kSymbol] : members.names) {
    if (Of(kSymbol).empty()) kept_.insert(kName);
  }
}

std::string_view OwnTypeNames::OfAnyClass(std::string_view name) {
  const auto kShared = shared_.find(name);
  if (kShared == shared_.end()) return {};
  if (!kept_.contains(name)) return kShared->second;
  named_in_any_class_.insert(name);
  return {};
}

std::string_view OwnTypeNames::Of(const ClassDecl& cls,
                                  std::string_view name) const {
  const auto kFound = own_.find({&cls, name});
  return kFound == own_.end() ? std::string_view{} : kFound->second;
}

std::string_view OwnTypeNames::Of(const DataType* type) const {
  const auto kFound = typedefs_.find(type);
  return kFound == typedefs_.end() ? std::string_view{} : kFound->second;
}

std::string_view OwnTypeNames::Of(const ValueSymbol& symbol) const {
  return symbol.kind == SymbolKind::kType ? Of(symbol.type)
                                          : std::string_view{};
}

void OwnTypeNames::NameUses(const CompilationUnit& unit, ValueScopes& scopes,
                            TypeNameWalk& walk) {
  OwnTypeUses(*this, scopes, walk).WalkUnit(unit);
  for (PackageDecl* package : unit.packages) {
    const NameScope& scope = scopes.PackageScope(package->name);
    std::vector<std::string_view> own;
    for (const std::string_view kName : package->names_referred_to) {
      const ValueSymbol* found = scopes.FindHere(kName, scope);
      if (found != nullptr) own.push_back(Of(*found));
    }
    package->names_referred_to.insert(own.begin(), own.end());
  }
}

void OwnTypeNames::NameTypedefs(const TypeDefinitions& definitions) const {
  for (const TypeDefinition& definition : definitions.All()) {
    const std::string_view kOwn = Of(definition.type);
    if (!kOwn.empty()) definitions.Rename(definition, kOwn);
  }
}

void OwnTypeNames::NameMembers(ClassDecl& cls) const {
  const std::vector<ClassMember*> kMembers = std::exchange(cls.members, {});
  for (ClassMember* member : kMembers) {
    cls.members.push_back(member);
    const std::string_view kWritten = member->name;
    if (member->typedef_item == nullptr) continue;
    member->name = member->typedef_item->name;
    if (member->name == kWritten || IsForwardTypedef(*member->typedef_item) ||
        !named_in_any_class_.contains(kWritten))
      continue;
    auto* alias = arena_.Create<ModuleItem>();
    alias->kind = ModuleItemKind::kTypedef;
    alias->name = kWritten;
    alias->loc = member->typedef_item->loc;
    alias->is_second_name = true;
    alias->is_localparam = member->typedef_item->is_localparam;
    alias->typedef_type = TypeNamed({}, member->name);
    auto* written = arena_.Create<ClassMember>(*member);
    written->name = kWritten;
    written->typedef_item = alias;
    cls.members.push_back(written);
  }
}

void OwnTypeNames::NameParameters(ClassDecl& cls) const {
  for (auto& [name, value] : cls.params) {
    const std::string_view kOwn = Of(cls, name);
    if (kOwn.empty()) continue;
    Replace(cls.type_param_names, name, kOwn);
    Replace(cls.localparam_port_names, name, kOwn);
    Replace(cls.type_param_restrictions, name, kOwn);
    name = kOwn;
  }
}

}  // namespace delta
