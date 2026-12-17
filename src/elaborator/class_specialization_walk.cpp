#include "elaborator/class_specialization_walk.h"

#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

static DataType TypeNamed(std::string_view scope_name, std::string_view name) {
  DataType named;
  named.kind = DataTypeKind::kNamed;
  named.scope_name = scope_name;
  named.type_name = name;
  return named;
}

static std::vector<DataType> AssignmentsOfLast(const DataType& type) {
  if (type.scope_param_assignment_written && !type.param_assignment_written) {
    return {};
  }
  return type.type_params;
}

NameScope ClassSpecializationWalk::HeaderScopeOf(const ClassDecl& cls,
                                                 const NameScope& scope) {
  NameScope parameters;
  parameters.outer = scope.outer;
  for (const auto& [kName, kValue] : cls.params) {
    parameters.names[kName] = scope.names.at(kName);
  }
  return parameters;
}

const ClassDecl* ClassSpecializationWalk::BaseOf(const ClassDecl& cls,
                                                 const NameScope& scope) const {
  return Scopes().ClassDeclaredAs(
      TypeNamed(cls.base_class_scope, cls.base_class), *scope.outer);
}

void ClassSpecializationWalk::VisitExpr(const Expr& e, const NameScope& scope) {
  if (!e.has_param_spec) return;
  const SpecializationSite kSite{e.range.start, scope, scope};
  if (e.kind == ExprKind::kMemberAccess) {
    if (e.lhs->kind != ExprKind::kIdentifier) return;
    EnterNamed(e.lhs->text, e.rhs->text, SpecializationArguments(e), kSite);
  } else {
    EnterNamed(e.scope_prefix, e.text, SpecializationArguments(e), kSite);
  }
}

void ClassSpecializationWalk::VisitType(const DataType& type, SourceLoc loc,
                                        const NameScope& scope) {
  const SpecializationSite kSite{loc, scope, scope};
  for (const DataType& specialized : type.specialized_scopes) {
    Enter(specialized, specialized.type_params, kSite);
  }
  if (type.kind == DataTypeKind::kNamed) {
    Enter(type, AssignmentsOfLast(type), kSite);
  }
}

void ClassSpecializationWalk::VisitClass(const ClassDecl& cls,
                                         const NameScope& scope) {
  const NameScope kParameters = HeaderScopeOf(cls, scope);
  const SpecializationSite kHeader{cls.range.start, *scope.outer, kParameters};
  EnterNamed(cls.base_class_scope, cls.base_class, cls.base_class_type_params,
             kHeader);
  for (const auto* refs : {&cls.extends_interfaces, &cls.implements_types}) {
    for (const InterfaceRef& ref : *refs) {
      EnterNamed(ref.scope, ref.name, ref.type_params, kHeader);
    }
  }
}

void ClassSpecializationWalk::Enter(const DataType& named,
                                    const std::vector<DataType>& assignments,
                                    const SpecializationSite& site) {
  const ClassDecl* cls = Scopes().ClassDeclaredAs(named, site.scope);
  if (cls != nullptr) VisitSpecialization(*cls, assignments, site);
}

void ClassSpecializationWalk::EnterNamed(
    std::string_view scope_name, std::string_view name,
    const std::vector<DataType>& assignments, const SpecializationSite& site) {
  Enter(TypeNamed(scope_name, name), assignments, site);
}

}  // namespace delta
