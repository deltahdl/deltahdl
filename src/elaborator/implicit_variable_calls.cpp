#include "elaborator/implicit_variable_calls.h"

#include <format>
#include <string_view>
#include <unordered_set>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool DeclaredInside(const ModuleItem& function, std::string_view name) {
  if (name.empty()) return false;
  for (const FunctionArg& formal : function.func_args) {
    if (formal.name == name) return true;
  }
  for (const Stmt* stmt : function.func_body_stmts) {
    const bool kVariable =
        stmt->kind == StmtKind::kVarDecl && stmt->var_name == name;
    if (kVariable || stmt->label == name) return true;
  }
  return false;
}

SourceLoc NameLoc(const Expr& name) {
  return name.kind == ExprKind::kMemberAccess ? name.rhs->range.start
                                              : name.range.start;
}

class ImplicitVariableWalk : public ScopedWalk {
 public:
  ImplicitVariableWalk(const CompilationUnit& unit, DiagEngine& diag)
      : ScopedWalk(unit), diag_(diag) {}

 private:
  void VisitStmt(const Stmt& stmt, const NameScope&) override {
    if (stmt.kind == StmtKind::kExprStmt) names_.insert(stmt.expr);
  }

  void VisitExpr(const Expr& e, const NameScope& scope) override {
    if (e.kind == ExprKind::kSelect && e.base != nullptr) {
      Judge(*e.base, scope);
      JudgeFunction(*e.base, {}, scope);
      names_.insert(e.base);
    }
    if (e.kind == ExprKind::kMemberAccess) {
      names_.insert(e.lhs);
      names_.insert(e.rhs);
      if (!e.is_scope_resolution) {
        Judge(*e.lhs, scope);
        JudgeFunction(*e.lhs, e.rhs->text, scope);
      }
    }
    if (e.kind == ExprKind::kCall) names_.insert(e.lhs);
    if (e.sequence_reading != nullptr) KeepListedNames(&e);
    if (names_.erase(&e) == 0) JudgeOperand(e, scope);
  }

  void KeepListedNames(const Expr* e) {
    if (e == nullptr) return;
    names_.insert(e);
    ForEachExprChild(e, [this](const Expr* name) { KeepListedNames(name); });
  }

  void JudgeOperand(const Expr& e, const NameScope& scope) {
    if (e.kind != ExprKind::kIdentifier && e.kind != ExprKind::kMemberAccess) {
      return;
    }
    const ModuleItem* function = Scopes().FunctionNamedBy(e, scope);
    if (function != nullptr &&
        function->return_type.kind == DataTypeKind::kVoid) {
      ReportVoidOperand(e, *function);
    }
  }

  void ReportVoidOperand(const Expr& name, const ModuleItem& function) {
    diag_.Error(NameLoc(name),
                std::format("void function '{}' used as expression operand",
                            function.name),
                Subclause("13.4.1"));
  }

  void JudgeFunction(const Expr& name, std::string_view member,
                     const NameScope& scope) {
    const ModuleItem* function = Scopes().FunctionNamedBy(name, scope);
    if (function == nullptr || DeclaredInside(*function, member)) return;
    if (function->return_type.kind == DataTypeKind::kVoid) {
      ReportVoidOperand(name, *function);
      return;
    }
    diag_.Error(NameLoc(name),
                std::format("a call of '{}' used as an implicit variable "
                            "shall include its parentheses, even when it "
                            "passes no arguments",
                            function->name),
                Subclause("13.4.1"));
  }

  void VisitType(const DataType&, SourceLoc, const NameScope&) override {}

  void VisitClass(const ClassDecl&, const NameScope&) override {}

  void Judge(const Expr& e, const NameScope& scope) {
    if (e.kind != ExprKind::kMemberAccess || e.is_scope_resolution ||
        !IsBuiltinMethodNameWithoutArguments(e.rhs->text)) {
      return;
    }
    const ScopedValue kReceiver = Scopes().ValueOf(*e.lhs, scope);
    if (!Scopes().MethodOn(kReceiver, e.rhs->text, false).is_method ||
        !reported_.insert(&e).second) {
      return;
    }
    diag_.Error(e.rhs->range.start,
                "a built-in method call used as an implicit variable shall "
                "include its parentheses",
                Subclause("5.13"));
  }

  DiagEngine& diag_;
  std::unordered_set<const Expr*> reported_;
  std::unordered_set<const Expr*> names_;
};

}  // namespace

void ReportBareCallsAsImplicitVariables(const CompilationUnit& unit,
                                        DiagEngine& diag) {
  ImplicitVariableWalk(unit, diag).WalkUnit(unit);
}

}  // namespace delta
