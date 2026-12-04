#include <format>
#include <string_view>

#include "common/diagnostic.h"
#include "elaborator/design_name_lookup.h"
#include "elaborator/elaborator_call_targets_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

const ModuleItem* MethodIn(const ClassDecl* cls, std::string_view name,
                           const DataScope& scope) {
  const ClassMember* method =
      cls == nullptr ? nullptr
                     : ChainMember(*cls, ClassMemberKind::kMethod, name, scope);
  return method == nullptr ? nullptr : method->method;
}

const ModuleItem* ScopedTarget(const Expr& callee, const DataScope& scope) {
  const std::string_view kScope = callee.lhs->text;
  const std::string_view kName = callee.rhs->text;
  if (kScope == "$unit") return SubroutineAmong(scope.unit.cu_items, kName);
  if (const PackageDecl* package = FindPackage(&scope.unit, kScope)) {
    return SubroutineAmong(package->items, kName);
  }
  return MethodIn(ClassIn(scope.unit, scope.Site(), kScope), kName, scope);
}

const ModuleDecl* ElementHeldBy(std::string_view name, const DataScope& scope) {
  if (const DeclaredVar* var = scope.Declared(name)) {
    const bool kInterfaceTyped =
        var->type->kind == DataTypeKind::kNamed ||
        var->type->kind == DataTypeKind::kVirtualInterface;
    return kInterfaceTyped ? FindDefinition(&scope.unit, var->type->type_name)
                           : nullptr;
  }
  for (const ModuleItem* item : scope.items) {
    if (item->kind == ModuleItemKind::kModuleInst && item->inst_name == name) {
      return FindDefinition(&scope.unit, item->inst_module);
    }
  }
  return nullptr;
}

const ModuleItem* HeldTarget(const Expr& callee, const DataScope& scope) {
  const Expr& holder = *callee.lhs;
  const std::string_view kName = callee.rhs->text;
  const bool kNamedHolder = holder.kind == ExprKind::kIdentifier;
  if (kNamedHolder && scope.cls != nullptr && holder.text == "this") {
    return MethodIn(scope.cls, kName, scope);
  }
  if (kNamedHolder && scope.cls != nullptr && holder.text == "super") {
    return MethodIn(BaseClassIn(scope.unit, scope.Site(), *scope.cls), kName,
                    scope);
  }
  if (const ClassDecl* cls = HandleClass(holder, scope)) {
    return MethodIn(cls, kName, scope);
  }
  const ModuleDecl* element =
      kNamedHolder ? ElementHeldBy(holder.text, scope) : nullptr;
  return element == nullptr ? nullptr : SubroutineAmong(element->items, kName);
}

const ModuleItem* CallTarget(const Expr& callee, const DataScope& scope) {
  if (callee.kind == ExprKind::kIdentifier) {
    return MethodIn(scope.cls, callee.text, scope);
  }
  if (callee.kind != ExprKind::kMemberAccess) return nullptr;
  return callee.is_scope_resolution ? ScopedTarget(callee, scope)
                                    : HeldTarget(callee, scope);
}

bool ReturnsNothing(const ModuleItem& subroutine) {
  const bool kFunction = subroutine.kind == ModuleItemKind::kFunctionDecl ||
                         (subroutine.kind == ModuleItemKind::kDpiImport &&
                          !subroutine.dpi_is_task);
  return kFunction && subroutine.return_type.kind == DataTypeKind::kVoid;
}

}  // namespace

void ReportVoidOperand(const Expr& e, const DataScope& scope,
                       DiagEngine& diag) {
  if (e.kind != ExprKind::kCall || e.lhs == nullptr ||
      &e == scope.statement_call) {
    return;
  }
  const ModuleItem* target = CallTarget(*e.lhs, scope);
  if (target == nullptr || !ReturnsNothing(*target)) return;
  diag.Error(e.range.start,
             std::format("void function '{}' used as expression operand",
                         target->name),
             Subclause("13.4.1"));
}

void ReportVoidOperandsIn(const Expr* e, const DataScope& scope,
                          DiagEngine& diag) {
  if (e == nullptr) return;
  ReportVoidOperand(*e, scope, diag);
  ForEachExprChild(
      e, [&](const Expr* child) { ReportVoidOperandsIn(child, scope, diag); });
}

}  // namespace delta
