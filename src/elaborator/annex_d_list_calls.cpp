#include "elaborator/annex_d_list_calls.h"

#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"

namespace delta {

namespace {

bool IsListCall(const Expr* e) {
  return e->kind == ExprKind::kSystemCall && e->callee == "$list";
}

bool IsScopeName(const Expr* e) {
  if (e->is_parenthesized) return false;
  switch (e->kind) {
    case ExprKind::kIdentifier:
      return e->scope_prefix.empty() || e->scope_prefix == "$root";
    case ExprKind::kMemberAccess:
      return !e->is_scope_resolution && IsScopeName(e->lhs);
    case ExprKind::kSelect:
      return e->index_end == nullptr && IsScopeName(e->base);
    default:
      return false;
  }
}

bool WellFormedListStatement(const Expr& call) {
  if (!call.has_arg_list) return true;
  return call.args.size() == 1 && IsScopeName(call.args[0]);
}

class ListCallForms {
 public:
  explicit ListCallForms(DiagEngine& diag) : diag_(diag) {}

  void CheckRoutine(const ModuleItem* routine) {
    for (const Stmt* s : routine->func_body_stmts) CheckStmt(s);
  }

  void CheckClass(const ClassDecl* cls) {
    ForEachClassBodyItem(cls, [this](const ModuleItem* m) { CheckRoutine(m); });
  }

  void CheckUnit(const CompilationUnit& unit) {
    for (const ClassDecl* cls : unit.classes) CheckClass(cls);
    CheckItems(unit.cu_items);
    for (const PackageDecl* pkg : unit.packages) CheckItems(pkg->items);
  }

  void CheckInstanceTree(const RtlirModule* mod) {
    if (mod == nullptr) return;
    CheckModule(*mod);
    for (const RtlirModuleInst& child : mod->children) {
      CheckInstanceTree(child.resolved);
    }
  }

 private:
  void CheckModule(const RtlirModule& mod) {
    for (const RtlirProcess& proc : mod.processes) CheckStmt(proc.body);
    for (const RtlirContAssign& assign : mod.assigns) {
      CheckExpr(assign.rhs, false);
    }
    for (const RtlirVariable& var : mod.variables) {
      CheckExpr(var.init_expr, false);
    }
    for (const ModuleItem* routine : mod.function_decls) CheckRoutine(routine);
    for (const RtlirGenBlockSubroutine& sub : mod.gen_block_subroutines) {
      CheckRoutine(sub.decl);
    }
    for (const ClassDecl* cls : mod.class_decls) CheckClass(cls);
    for (const RtlirGenBlockClass& cls : mod.gen_block_classes) {
      CheckClass(cls.decl);
    }
  }

  void CheckItems(const std::vector<ModuleItem*>& items) {
    ForEachBodyOwningItem(items,
                          [this](const ModuleItem* m) { CheckRoutine(m); });
  }

  void CheckStmt(const Stmt* s) {
    if (s == nullptr) return;
    const Expr* statement_call =
        s->kind == StmtKind::kExprStmt ? s->expr : nullptr;
    ForEachChildExpr(s,
                     [&](const Expr* e) { CheckExpr(e, e == statement_call); });
    ForEachChildStmt(s, [this](const Stmt* sub) { CheckStmt(sub); });
  }

  void CheckExpr(const Expr* e, bool is_statement) {
    if (e == nullptr) return;
    if (IsListCall(e) && checked_.insert(e).second &&
        !(is_statement && WellFormedListStatement(*e))) {
      diag_.Error(e->range.start,
                  "$list is written as a task statement with no argument or "
                  "with one hierarchical name, and this call is not",
                  Subclause("D.6"));
    }
    ForEachExprChild(e, [this](const Expr* child) { CheckExpr(child, false); });
  }

  DiagEngine& diag_;
  std::unordered_set<const Expr*> checked_;
};

}  // namespace

void ReportMalformedListCalls(const RtlirDesign& design,
                              const CompilationUnit& unit, DiagEngine& diag) {
  ListCallForms forms(diag);
  for (const RtlirModule* top : design.top_modules) {
    forms.CheckInstanceTree(top);
  }
  forms.CheckUnit(unit);
  for (const CompilationUnit* other : design.compilation_units) {
    forms.CheckUnit(*other);
  }
}

}  // namespace delta
