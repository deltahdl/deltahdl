#include "elaborator/restricted_function_calls.h"

#include <format>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/subroutine_names.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using Items = std::vector<ModuleItem*>;

constexpr std::string_view kInEventExpression = "an event expression";
constexpr std::string_view kInProceduralContinuousAssignment =
    "a procedural continuous assignment";
constexpr std::string_view kInContinuousAssignment = "a continuous assignment";
constexpr std::string_view kInInitializer = "a declaration's initializer";
constexpr std::string_view kInPortConnection = "a port connection";

// The direction of the first formal that bars a call of the function from
// where §13.4 restricts it, or nothing; a const ref formal does not.
std::string_view BarringDirection(const ModuleItem* callee) {
  if (callee == nullptr || IsTaskDeclaration(callee)) return {};
  for (const FunctionArg& arg : callee->func_args) {
    if (arg.direction == Direction::kOutput) return "output";
    if (arg.direction == Direction::kInout) return "inout";
    if (arg.direction == Direction::kRef && !arg.is_const) return "ref";
  }
  return {};
}

std::string Spelling(const Expr& name) {
  if (name.kind != ExprKind::kMemberAccess) return std::string(name.text);
  return std::format("{}{}{}", Spelling(*name.lhs),
                     name.is_scope_resolution ? "::" : ".", name.rhs->text);
}

bool IsGenerateConstruct(ModuleItemKind kind) {
  return kind == ModuleItemKind::kGenerateIf ||
         kind == ModuleItemKind::kGenerateCase ||
         kind == ModuleItemKind::kGenerateFor;
}

// Walks one scope's items, and the scopes nested in them, for the calls
// §13.4 restricts. The innermost of the scope's item lists is the one
// walked.
class RestrictedCalls {
 public:
  RestrictedCalls(SubroutineNameScope scope, DiagEngine& diag)
      : scope_(std::move(scope)), diag_(diag) {}

  void WalkScope() const {
    const SubroutineNames kNames(scope_, nullptr);
    for (const ModuleItem* item : *scope_.items.front()) {
      WalkItem(*item, kNames);
    }
  }

  void WalkClass(const ClassDecl& cls) const {
    SubroutineNameScope scope = scope_;
    scope.classes.insert(scope.classes.begin(), &cls);
    const RestrictedCalls kInner(std::move(scope), diag_);
    for (const ClassMember* member : cls.members) {
      if (member->kind == ClassMemberKind::kMethod) {
        kInner.WalkSubroutine(*member->method);
      }
      if (member->nested_class != nullptr) {
        kInner.WalkClass(*member->nested_class);
      }
    }
  }

 private:
  RestrictedCalls Inner(const Items& items) const {
    SubroutineNameScope scope = scope_;
    scope.items.insert(scope.items.begin(), &items);
    return {std::move(scope), diag_};
  }

  void WalkItem(const ModuleItem& item, const SubroutineNames& names) const {
    Check(item.init_expr, names, kInInitializer);
    if (item.kind == ModuleItemKind::kContAssign) {
      Check(item.assign_rhs, names, kInContinuousAssignment);
    }
    if (item.kind == ModuleItemKind::kModuleInst) {
      WalkPortConnections(item, names);
    }
    if (IsProceduralItemKind(item.kind)) WalkProcedure(item);
    if (item.kind == ModuleItemKind::kFunctionDecl ||
        item.kind == ModuleItemKind::kTaskDecl) {
      WalkSubroutine(item);
    }
    if (IsGenerateConstruct(item.kind)) WalkGenerate(item);
    if (item.kind == ModuleItemKind::kClassDecl) WalkClass(*item.class_decl);
  }

  void WalkPortConnections(const ModuleItem& inst,
                           const SubroutineNames& names) const {
    for (const auto& connection : inst.inst_ports) {
      Check(connection.second, names, kInPortConnection);
    }
  }

  void WalkGenerate(const ModuleItem& construct) const {
    for (const ModuleItem* branch = &construct; branch != nullptr;
         branch = branch->gen_else) {
      Inner(branch->gen_body).WalkScope();
      for (const GenerateCaseItem& item : branch->gen_case_items) {
        Inner(item.body).WalkScope();
      }
    }
  }

  void WalkProcedure(const ModuleItem& item) const {
    SubroutineNames names(scope_, nullptr);
    names.AddLocals(item.body);
    for (const EventExpr& event : item.sensitivity) {
      CheckEvent(event, names);
    }
    WalkStmt(item.body, names);
  }

  void WalkSubroutine(const ModuleItem& item) const {
    const SubroutineNameScope kScope = InMethodClass(scope_, item);
    const SubroutineNames kNames(kScope, &item);
    for (const Stmt* s : item.func_body_stmts) WalkStmt(s, kNames);
  }

  void WalkStmt(const Stmt* s, const SubroutineNames& names) const {
    if (s == nullptr) return;
    for (const EventExpr& event : s->events) CheckEvent(event, names);
    if (s->kind == StmtKind::kAssign || s->kind == StmtKind::kForce) {
      Check(s->rhs, names, kInProceduralContinuousAssignment);
    }
    ForEachChildStmt(s, [&](const Stmt* sub) { WalkStmt(sub, names); });
  }

  void CheckEvent(const EventExpr& event, const SubroutineNames& names) const {
    Check(event.signal, names, kInEventExpression);
    Check(event.iff_condition, names, kInEventExpression);
  }

  void Check(const Expr* e, const SubroutineNames& names,
             std::string_view context) const {
    auto report = [&](const Expr* sub) {
      if (sub->kind != ExprKind::kCall) return;
      const std::string_view kDirection = BarringDirection(names.Called(*sub));
      if (kDirection.empty()) return;
      diag_.Error(sub->range.start,
                  std::format("function '{}' has {} argument; cannot be "
                              "called in {}",
                              Spelling(*sub->lhs), kDirection, context),
                  Subclause("13.4"));
    };
    ForEachExprUnder(e, report);
  }

  SubroutineNameScope scope_;
  DiagEngine& diag_;
};

}  // namespace

void ReportRestrictedCallsInElement(const ModuleDecl& decl,
                                    const CompilationUnit& unit,
                                    DiagEngine& diag) {
  RestrictedCalls({.unit = &unit, .items = {&decl.items}, .ports = &decl.ports},
                  diag)
      .WalkScope();
}

void ReportRestrictedCallsOutsideElements(const CompilationUnit& unit,
                                          DiagEngine& diag) {
  for (const PackageDecl* pkg : unit.packages) {
    RestrictedCalls({.unit = &unit, .items = {&pkg->items}, .sees_unit = false},
                    diag)
        .WalkScope();
  }
  const RestrictedCalls kInUnit({.unit = &unit, .items = {&unit.cu_items}},
                                diag);
  kInUnit.WalkScope();
  for (const ClassDecl* cls : unit.classes) kInUnit.WalkClass(*cls);
}

}  // namespace delta
