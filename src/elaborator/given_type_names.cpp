#include "elaborator/given_type_names.h"

#include <cstddef>
#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/assertion_body_slots.h"
#include "elaborator/class_specialization_walk.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/type_naming.h"
#include "elaborator/type_parameter_values.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "parser/constraint_exprs.h"
#include "parser/member_type.h"

namespace delta {

namespace {

class GivenTypeNames : public TypeNaming {
 public:
  GivenTypeNames(const TypeDefinitions& definitions,
                 const TypeNamingTools& tools)
      : TypeNaming(tools), definitions_(definitions) {}

 private:
  bool IsMistaken(std::string_view name,
                  const NamedType& named) const override {
    return named.scope->cls == nullptr &&
           (IsReachedBy(PathOf(named)) ||
            definitions_.IsDeclaredBeside(name, *named.scope));
  }

  bool IsReachedBy(const std::vector<std::string_view>& path) const override {
    return !path.empty() && path.front() != "$unit";
  }

  void Rename(Expr& name, std::string_view spelled,
              const NamedType& named) const override {
    const std::vector<std::string_view> kPath = PathOf(named);
    if (!IsReachedBy(kPath)) {
      TypeNaming::Rename(name, spelled, named);
      return;
    }
    Expr* const kInPackage =
        MemberOf(kPath.front(), spelled, name.range.start, Storage());
    kInPackage->is_scope_resolution = true;
    name.text = {};
    if (name.kind == ExprKind::kCast) {
      name.rhs = kInPackage;
    } else {
      name.kind = ExprKind::kMemberAccess;
      name.is_scope_resolution = true;
      name.lhs = kInPackage->lhs;
      name.rhs = kInPackage->rhs;
    }
  }

  const TypeDefinitions& definitions_;
};

class GivenTypes : public ScopedWalk {
 public:
  GivenTypes(ValueScopes& scopes, GivenTypeNames& names)
      : ScopedWalk(scopes), names_(names) {}

 private:
  void VisitExpr(const Expr& e, const NameScope& scope) override {
    if (!e.has_param_spec) return;
    const bool kIsAccess = e.kind == ExprKind::kMemberAccess;
    if (kIsAccess && e.lhs->kind != ExprKind::kIdentifier) return;
    const DataType kNamed = kIsAccess ? TypeNamed(e.lhs->text, e.rhs->text)
                                      : TypeNamed(e.scope_prefix, e.text);
    const ClassDecl* cls = Scopes().ClassDeclaredAs(kNamed, scope);
    const std::vector<DataType> kGiven = SpecializationArguments(e);
    for (std::size_t i = 0; i < kGiven.size(); ++i) {
      if (e.elements[i] != nullptr && GivesAType(kNamed, cls, kGiven[i], i))
        names_.NameArgument(e.elements[i], WriterAt(e.range.start, scope));
    }
  }

  void VisitType(const DataType& type, SourceLoc loc,
                 const NameScope& scope) override {
    if (type.kind == DataTypeKind::kNamed) NameNamed(type, type, loc, scope);
    for (const StructMember& member : type.struct_members) {
      if (member.nested_type != nullptr) {
        VisitType(*member.nested_type, loc, scope);
      } else if (member.type_kind == DataTypeKind::kNamed) {
        NameNamed(member, TypeOfMember(member), loc, scope);
      }
    }
  }

  template <typename Named>
  void NameNamed(const Named& named, const DataType& written, SourceLoc loc,
                 const NameScope& scope) {
    for (const DataType& specialized : named.specialized_scopes)
      NameArguments(specialized, specialized.type_params, loc, scope);
    const bool kOfTheScope = written.scope_param_assignment_written &&
                             !written.param_assignment_written;
    NameArguments(kOfTheScope ? written.specialized_scopes.back() : written,
                  named.type_params, loc, scope);
  }

  void VisitClass(const ClassDecl& cls, const NameScope& scope) override {
    const NameScope kHeader = HeaderScopeOf(cls, scope);
    const SourceLoc kLoc = cls.range.start;
    NameArguments(TypeNamed(cls.base_class_scope, cls.base_class),
                  cls.base_class_type_params, kLoc, kHeader);
    NameArguments(TypeNamed({}, cls.base_class_scope),
                  cls.base_class_scope_type_params, kLoc, kHeader);
    for (const auto* refs : {&cls.extends_interfaces, &cls.implements_types}) {
      for (const InterfaceRef& ref : *refs)
        NameArguments(TypeNamed(ref.scope, ref.name), ref.type_params, kLoc,
                      kHeader);
    }
  }

  void VisitConstraints(const ClassMember& block,
                        const NameScope& scope) override {
    ForEachConstraintExpr(block, [&](const Expr* e) { WalkExpr(e, scope); });
  }

  void NameArguments(const DataType& named, const std::vector<DataType>& given,
                     SourceLoc loc, const NameScope& scope) {
    if (given.empty()) return;
    const ClassDecl* cls = Scopes().ClassDeclaredAs(named, scope);
    for (std::size_t i = 0; i < given.size(); ++i) {
      if (GivesAType(named, cls, given[i], i))
        names_.NameIn(const_cast<DataType&>(given[i]), WriterAt(loc, scope));
    }
  }

  static TypeDefinition WriterAt(SourceLoc loc, const NameScope& scope) {
    return {.type = nullptr,
            .name = {},
            .loc = loc,
            .scope = &scope,
            .order = kPlacedByText,
            .item = nullptr,
            .is_parameter = false};
  }

  GivenTypeNames& names_;
};

}  // namespace

void NameGivenTypes(const CompilationUnit& unit, ValueScopes& scopes,
                    const TypeDefinitions& definitions,
                    const TypeNamingTools& tools) {
  GivenTypeNames names(definitions, tools);
  GivenTypes(scopes, names).WalkUnit(unit);
}

}  // namespace delta
