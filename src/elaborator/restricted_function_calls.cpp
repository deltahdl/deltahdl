#include "elaborator/restricted_function_calls.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/class_default_specialization.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/std_package.h"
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

std::string_view BuiltInBarringDirection(const StdMethodPrototype& method,
                                         const Expr& call) {
  if (method.kind == StdMethodKind::kTask) return {};
  const std::size_t kGiven = std::min(call.args.size(), method.formals.size());
  for (std::size_t i = 0; i < kGiven; ++i) {
    if (method.formals[i].by_reference && call.args[i] != nullptr) return "ref";
  }
  return {};
}

std::string_view BarringDirection(const NamedCallee& named, const Expr& call) {
  if (named.prototype != nullptr) {
    return BuiltInBarringDirection(*named.prototype, call);
  }
  const ModuleItem* callee = named.subroutine;
  if (callee == nullptr || IsTaskDeclaration(callee)) return {};
  for (const FunctionArg& arg : callee->func_args) {
    if (arg.direction == Direction::kOutput) return "output";
    if (arg.direction == Direction::kInout) return "inout";
    if (arg.direction == Direction::kRef && !arg.is_const) return "ref";
  }
  return {};
}

bool GivesEveryFormal(const Expr& call, const StdMethodPrototype& method) {
  return call.args.size() == method.formals.size() &&
         !std::ranges::contains(call.args, nullptr);
}

std::string SpecializationKey(const WrittenSpecialization& found) {
  std::string key = std::format("{}", static_cast<const void*>(found.cls));
  for (const DataType& arg : found.args) {
    key += std::format("|{}|{}::{}|{}", static_cast<int>(arg.kind),
                       arg.scope_name, arg.type_name, arg.param_arg_name);
  }
  return key;
}

std::string Spelling(const Expr& name) {
  if (name.kind == ExprKind::kSelect) {
    return std::format("{}[{}]", Spelling(*name.base), Spelling(*name.index));
  }
  if (name.kind == ExprKind::kCall) return Spelling(*name.lhs) + "()";
  if (name.kind == ExprKind::kTernary) {
    return std::format("({} ? {} : {})", Spelling(*name.condition),
                       Spelling(*name.true_expr), Spelling(*name.false_expr));
  }
  if (name.kind != ExprKind::kMemberAccess) return std::string(name.text);
  return std::format("{}{}{}", Spelling(*name.lhs),
                     name.is_scope_resolution ? "::" : ".", name.rhs->text);
}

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
    ForEachChildExpr(s, [&](const Expr* e) { CheckGiven(e, names); });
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
      const std::string_view kDirection =
          BarringDirection(names.Callee(*sub), *sub);
      if (kDirection.empty()) return;
      diag_.ErrorOnce(sub->range.start,
                      std::format("function '{}' has {} argument; cannot be "
                                  "called in {}",
                                  Spelling(*sub->lhs), kDirection, context),
                      Subclause("13.4"));
    };
    ForEachExprUnder(e, report);
    CheckGiven(e, names);
  }

  void CheckGiven(const Expr* e, const SubroutineNames& names) const {
    auto report = [&](const Expr* sub) {
      if (sub->kind != ExprKind::kCall || sub->args.empty()) return;
      const StdMethodPrototype* method = names.Callee(*sub).prototype;
      if (method == nullptr || !method->all_or_none ||
          GivesEveryFormal(*sub, *method)) {
        return;
      }
      diag_.ErrorOnce(sub->range.start,
                      std::format("method '{}' takes either no argument or "
                                  "both of its counts",
                                  method->name),
                      Subclause("19.8"));
    };
    ForEachExprUnder(e, report);
  }

  SubroutineNameScope scope_;
  DiagEngine& diag_;
};

}  // namespace

void ReportRestrictedCallsInElement(
    const ModuleDecl& decl, const CompilationUnit& unit,
    const std::vector<InstanceScope>& instance_path,
    const TypeActuals* type_actuals, DiagEngine& diag) {
  RestrictedCalls({.unit = &unit,
                   .items = {&decl.items},
                   .ports = &decl.ports,
                   .instance_path = instance_path,
                   .type_actuals = type_actuals},
                  diag)
      .WalkScope();
}

void ReportCallsInClassSpecializations(
    const CompilationUnit& unit,
    const std::vector<WrittenSpecialization>& specializations,
    DiagEngine& diag) {
  std::unordered_set<std::string> checked;
  for (const WrittenSpecialization& found : specializations) {
    if (!checked.insert(SpecializationKey(found)).second) continue;
    const TypeActuals kActuals = ClassTypeActuals(*found.cls, found.args);
    SubroutineNameScope where = ScopeDeclaring(*found.cls, unit);
    where.type_actuals = &kActuals;
    where.type_actuals_class = found.cls;
    RestrictedCalls(where, diag).WalkClass(*found.cls);
    where.classes.insert(where.classes.begin(), found.cls);
    for (const ClassMember* member : found.cls->members) {
      if (member->kind == ClassMemberKind::kMethod &&
          member->method->kind == ModuleItemKind::kFunctionDecl) {
        ReportTaskEnablesOnce(*member->method, where, diag);
      }
    }
  }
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
