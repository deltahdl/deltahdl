#include "elaborator/package_references.h"

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

class PackageReferenceWalk : public ScopedWalk {
 public:
  explicit PackageReferenceWalk(const CompilationUnit& unit)
      : ScopedWalk(unit) {}

  std::unordered_set<std::string_view> NamesReferredToBy(
      const PackageDecl& package) {
    names_.clear();
    WalkPackage(package);
    return std::move(names_);
  }

 private:
  void VisitExpr(const Expr& e, const NameScope& scope) override {
    if (parts_.erase(&e) != 0 || e.is_pattern_binding) return;
    KeepParts(e, scope);
    if (e.kind == ExprKind::kIdentifier || e.kind == ExprKind::kCast) {
      ReferToFirst({e.scope_prefix, e.text}, e.range.start, scope);
    } else if (e.kind == ExprKind::kCall && e.lhs == nullptr) {
      ReferTo(e.callee, e.range.start, scope);
    } else if (e.kind == ExprKind::kAssignmentPattern) {
      AimElements(e);
    }
    if (e.kind == ExprKind::kCast) {
      Aim(e.lhs, [&] { return TypeCastTo(e, scope); });
    }
  }

  void VisitType(const DataType& type, SourceLoc loc,
                 const NameScope& scope) override {
    std::vector<std::string_view> path = type.outer_scope_names;
    path.push_back(type.scope_name);
    path.push_back(type.type_name);
    ReferToFirst(path, loc, scope);
    ReferTo(type.enum_base_name, loc, scope);
    WalkExpr(type.enum_base_name_dim_left, scope);
    WalkExpr(type.enum_base_name_dim_right, scope);
    for (const EnumMember& member : type.enum_members) {
      WalkExpr(member.value, scope);
    }
  }

  void VisitClass(const ClassDecl& cls, const NameScope& scope) override {
    const SourceLoc kAt = cls.range.start;
    const NameScope& outer = *scope.outer;
    if (!cls.type_param_names.contains(cls.base_class)) {
      ReferToFirst({cls.base_class_scope, cls.base_class}, kAt, outer);
    }
    WalkTypes(cls.base_class_scope_type_params, kAt, scope);
    for (const auto* refs : {&cls.extends_interfaces, &cls.implements_types}) {
      for (const InterfaceRef& ref : *refs) {
        ReferToFirst({ref.scope, ref.name}, kAt, outer);
      }
    }
    for (const ClassMember* member : cls.members) {
      Aim(member->init_expr, [&] {
        return Declared(member->data_type, member->unpacked_dims.size(), scope);
      });
    }
  }

  void VisitItem(const ModuleItem& item, const NameScope& scope) override {
    Aim(item.init_expr, [&] {
      return Declared(item.data_type, item.unpacked_dims.size(), scope);
    });
    if (item.nettype_resolve_scope == nullptr) {
      ReferTo(item.nettype_resolve_func, item.loc, scope);
    } else {
      VisitType(*item.nettype_resolve_scope, item.loc, scope);
    }
  }

  void VisitInstance(const ModuleItem& item, const NameScope& scope) override {
    ReferTo(item.inst_module, item.loc, scope);
  }

  void VisitStmt(const Stmt& s, const NameScope& scope) override {
    Aim(s.var_init, [&] {
      return Declared(s.var_decl_type, s.var_unpacked_dims.size(), scope);
    });
    Aim(s.rhs, [&] { return Scopes().ValueOf(*s.lhs, scope); });
    if (s.kind == StmtKind::kReturn) {
      Aim(s.expr, [&] { return ResultAround(scope); });
    }
  }

  void VisitCovergroup(const CovergroupDecl& group, SourceLoc loc,
                       const NameScope& scope) override {
    std::unordered_set<std::string_view> points;
    for (const CoverageSpecOrOption& item : group.items) {
      if (item.cover_point != nullptr) points.insert(item.cover_point->label);
    }
    for (const CoverageSpecOrOption& item : group.items) {
      if (item.cover_cross == nullptr) continue;
      for (const CrossItem& crossed : item.cover_cross->items) {
        if (!points.contains(crossed.name)) ReferTo(crossed.name, loc, scope);
      }
    }
    for (const BlockEventTerm& term : group.event.block_event) {
      ReferTo(term.path.front(), loc, scope);
    }
  }

  void KeepParts(const Expr& e, const NameScope& scope) {
    if (e.kind == ExprKind::kTagged) parts_.insert(e.rhs);
    if (e.with_expr != nullptr || RandomizesAnObject(e)) {
      parts_.insert(e.args.begin(), e.args.end());
    }
    if (e.kind != ExprKind::kMemberAccess) return;
    parts_.insert(e.rhs);
    if (!e.is_scope_resolution) return;
    if (e.lhs->text == "local") {
      ReferTo(e.rhs->text, e.range.start, CallerOf(scope));
    } else if (Scopes().DeclaresPackage(e.lhs->text)) {
      parts_.insert(e.lhs);
    }
  }

  static bool RandomizesAnObject(const Expr& e) {
    return e.kind == ExprKind::kCall && e.lhs != nullptr &&
           e.lhs->kind == ExprKind::kMemberAccess &&
           !e.lhs->is_scope_resolution && e.lhs->rhs->text == "randomize";
  }

  static const NameScope& CallerOf(const NameScope& scope) {
    const NameScope* at = &scope;
    while (at->outer != nullptr && at->members == nullptr) at = at->outer;
    return at->outer == nullptr ? scope : *at->outer;
  }

  template <typename Target>
  void Aim(const Expr* e, Target target) {
    if (e == nullptr) return;
    if (e->kind == ExprKind::kAssignmentPattern) {
      targets_.insert_or_assign(e, target());
    } else if (e->kind == ExprKind::kTernary) {
      Aim(e->true_expr, target);
      Aim(e->false_expr, target);
    } else if (e->is_pattern_replication) {
      for (const Expr* element : e->elements) Aim(element, target);
    }
  }

  void AimElements(const Expr& pattern) {
    const auto kAt = targets_.find(&pattern);
    if (kAt == targets_.end()) return;
    ScopedValue target = kAt->second;
    targets_.erase(kAt);
    if (target.dims > 0) {
      --target.dims;
      for (const Expr* element : pattern.elements) {
        Aim(element, [&] { return target; });
      }
    } else if (target.members != nullptr) {
      AimMembers(pattern, target);
    }
  }

  void AimMembers(const Expr& pattern, const ScopedValue& target) {
    const std::vector<StructMember>& members = *target.members;
    const bool kKeyed = !pattern.pattern_keys.empty();
    for (std::size_t i = 0; i < pattern.elements.size(); ++i) {
      std::string_view name;
      if (kKeyed) {
        name = pattern.pattern_keys[i]->text;
      } else if (i < members.size()) {
        name = members[i].name;
      }
      const std::optional<ScopedValue> kMember =
          Scopes().StructMemberOf(target, name);
      if (!kMember) continue;
      if (kKeyed) parts_.insert(pattern.pattern_keys[i]);
      Aim(pattern.elements[i], [&] { return *kMember; });
    }
  }

  ScopedValue Declared(const DataType& type, std::size_t dims,
                       const NameScope& scope) const {
    ScopedValue value = Scopes().TypeOf(type, scope);
    value.dims += dims;
    return value;
  }

  ScopedValue TypeCastTo(const Expr& cast, const NameScope& scope) const {
    if (cast.rhs != nullptr) return Scopes().TypeNamedBy(*cast.rhs, scope);
    DataType named;
    named.kind = DataTypeKind::kNamed;
    named.type_name = cast.text;
    return Scopes().TypeOf(named, scope);
  }

  ScopedValue ResultAround(const NameScope& scope) const {
    const NameScope* at = &scope;
    while (at != nullptr && at->owner == nullptr) at = at->outer;
    return at == nullptr ? ScopedValue{}
                         : Scopes().TypeOf(at->owner->return_type, *at->outer);
  }

  void ReferToFirst(const std::vector<std::string_view>& path, SourceLoc at,
                    const NameScope& scope) {
    const auto kFirst = std::ranges::find_if_not(
        path, [](std::string_view name) { return name.empty(); });
    if (kFirst == path.end()) return;
    const bool kNamesPackage =
        std::next(kFirst) != path.end() && Scopes().DeclaresPackage(*kFirst);
    if (!kNamesPackage) ReferTo(*kFirst, at, scope);
  }

  void ReferTo(std::string_view name, SourceLoc at, const NameScope& from) {
    if (name.empty()) return;
    const NameScope* scope = &from;
    while (scope->outer != nullptr && !Holds(*scope, name, at)) {
      scope = scope->outer;
    }
    if (scope->outer == nullptr && !scope->names.contains(name)) {
      names_.insert(name);
    }
  }

  bool Holds(const NameScope& scope, std::string_view name,
             SourceLoc at) const {
    const ValueSymbol* found = Scopes().FindHere(name, scope);
    if (found == nullptr || found == &ValueScopes::UnknownMember()) {
      return false;
    }
    return found->where != &scope || !found->declared_at.IsValid() ||
           PrecedesInText(found->declared_at, at);
  }

  std::unordered_set<std::string_view> names_;
  std::unordered_set<const Expr*> parts_;
  std::unordered_map<const Expr*, ScopedValue> targets_;
};

bool HandsOnImports(const PackageDecl* package) {
  return std::ranges::any_of(package->items, [](const ModuleItem* item) {
    return item->kind == ModuleItemKind::kExportDecl;
  });
}

}  // namespace

void RecordPackageReferences(const CompilationUnit& unit) {
  if (std::ranges::none_of(unit.packages, HandsOnImports)) return;
  PackageReferenceWalk walk(unit);
  for (PackageDecl* package : unit.packages) {
    if (HandsOnImports(package)) {
      package->names_referred_to = walk.NamesReferredToBy(*package);
    }
  }
}

void AddImportedData(const CompilationUnit& unit, const ImportItem& import,
                     std::unordered_set<std::string_view>& names) {
  for (const PackageDecl* package : unit.packages) {
    if (package->name != import.package_name) continue;
    for (const ModuleItem* item : package->items) {
      const bool kData = item->kind == ModuleItemKind::kVarDecl ||
                         item->kind == ModuleItemKind::kNetDecl;
      if (kData && (import.is_wildcard || item->name == import.item_name)) {
        names.insert(item->name);
      }
    }
  }
}

}  // namespace delta
