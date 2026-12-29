#include <algorithm>
#include <format>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/block_name_space.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/local_variable_paths.h"
#include "elaborator/nba_automatic_target.h"
#include "elaborator/subroutine_names.h"
#include "elaborator/type_eval.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

void ValidateRefLifetime(const ModuleItem* func, DiagEngine& diag);
void ValidateConstRefWriteProtection(const ModuleItem* func, DiagEngine& diag);

static void CheckNoReturnInFork(const Stmt* s, bool in_production_code_block,
                                DiagEngine& diag) {
  if (!s) return;
  if (s->kind == StmtKind::kReturn) {
    if (!in_production_code_block) {
      diag.Error(s->range.start,
                 "return statement is not allowed inside a fork-join block",
                 Subclause("9.3.2"));
    }
    return;
  }
  bool in_production =
      in_production_code_block || s->kind == StmtKind::kRandsequence;
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    CheckNoReturnInFork(sub, in_production, diag);
  });
}

static void CheckExprForRefArgs(
    const Expr* e, const std::unordered_set<std::string_view>& ref_names,
    DiagEngine& diag) {
  if (!e) return;
  if (e->kind == ExprKind::kIdentifier && ref_names.count(e->text)) {
    diag.Error(e->range.start,
               std::format("ref argument '{}' cannot be used inside a "
                           "fork-join_any or fork-join_none block",
                           e->text),
               Subclause("9.3.2"));
    return;
  }
  CheckExprForRefArgs(e->lhs, ref_names, diag);
  CheckExprForRefArgs(e->rhs, ref_names, diag);
  CheckExprForRefArgs(e->condition, ref_names, diag);
  CheckExprForRefArgs(e->true_expr, ref_names, diag);
  CheckExprForRefArgs(e->false_expr, ref_names, diag);
  CheckExprForRefArgs(e->base, ref_names, diag);
  CheckExprForRefArgs(e->index, ref_names, diag);
  CheckExprForRefArgs(e->index_end, ref_names, diag);
  CheckExprForRefArgs(e->with_expr, ref_names, diag);
  CheckExprForRefArgs(e->stream_range, ref_names, diag);
  CheckExprForRefArgs(e->repeat_count, ref_names, diag);
  for (auto* arg : e->args) CheckExprForRefArgs(arg, ref_names, diag);
  for (auto* elem : e->elements) CheckExprForRefArgs(elem, ref_names, diag);
}

static void CheckStmtExprsForRefArgs(
    const Stmt* s, const std::unordered_set<std::string_view>& ref_names,
    bool is_fork_block_item, DiagEngine& diag) {
  if (!is_fork_block_item) CheckExprForRefArgs(s->var_init, ref_names, diag);
  CheckExprForRefArgs(s->expr, ref_names, diag);
  CheckExprForRefArgs(s->lhs, ref_names, diag);
  CheckExprForRefArgs(s->rhs, ref_names, diag);
  CheckExprForRefArgs(s->delay, ref_names, diag);
  CheckExprForRefArgs(s->cycle_delay, ref_names, diag);
  CheckExprForRefArgs(s->condition, ref_names, diag);
  CheckExprForRefArgs(s->for_cond, ref_names, diag);
  CheckExprForRefArgs(s->assert_expr, ref_names, diag);
  CheckExprForRefArgs(s->repeat_event_count, ref_names, diag);
  for (auto* dim : s->var_unpacked_dims)
    CheckExprForRefArgs(dim, ref_names, diag);
  for (auto& ev : s->events) {
    CheckExprForRefArgs(ev.signal, ref_names, diag);
    CheckExprForRefArgs(ev.iff_condition, ref_names, diag);
  }
  for (auto& ci : s->case_items)
    for (auto* p : ci.patterns) CheckExprForRefArgs(p, ref_names, diag);
  for (auto& ri : s->randcase_items)
    CheckExprForRefArgs(ri.first, ref_names, diag);
  for (auto* we : s->wait_order_events)
    CheckExprForRefArgs(we, ref_names, diag);
}

static void CheckStmtForRefArgs(
    const Stmt* s, const std::unordered_set<std::string_view>& ref_names,
    bool is_fork_block_item, DiagEngine& diag) {
  if (!s) return;
  CheckStmtExprsForRefArgs(s, ref_names, is_fork_block_item, diag);
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    CheckStmtForRefArgs(sub, ref_names, false, diag);
  });
}

static void CheckRefArgsInForkBlocks(
    const Stmt* s, const std::unordered_set<std::string_view>& ref_names,
    bool enclosed, DiagEngine& diag) {
  if (!s) return;
  bool is_async_fork =
      s->kind == StmtKind::kFork && (s->join_kind == TokenKind::kKwJoinAny ||
                                     s->join_kind == TokenKind::kKwJoinNone);
  if (is_async_fork && !enclosed) {
    for (auto* fs : s->fork_stmts) {
      bool is_block_item = (fs->kind == StmtKind::kVarDecl);
      CheckStmtForRefArgs(fs, ref_names, is_block_item, diag);
    }
  }
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    CheckRefArgsInForkBlocks(sub, ref_names, enclosed || is_async_fork, diag);
  });
}

static bool HasIntraAssignmentTiming(const Stmt* s) {
  if (s->kind != StmtKind::kBlockingAssign &&
      s->kind != StmtKind::kNonblockingAssign)
    return false;
  return s->delay != nullptr || !s->events.empty();
}

static void CheckFuncBodyTimeControl(const Stmt* s, DiagEngine& diag) {
  if (s->kind == StmtKind::kDelay || s->kind == StmtKind::kCycleDelay ||
      s->kind == StmtKind::kEventControl || s->kind == StmtKind::kWait ||
      s->kind == StmtKind::kWaitFork || s->kind == StmtKind::kWaitOrder ||
      s->kind == StmtKind::kExpect || HasIntraAssignmentTiming(s)) {
    diag.Error(s->range.start,
               "time-controlling statement is not allowed inside a function",
               Subclause("13.4"));
  }
}

static void CheckFuncBodyVarDecl(const Stmt* s, std::string_view func_name,
                                 DiagEngine& diag) {
  if (s->kind != StmtKind::kVarDecl) return;
  if (!func_name.empty() && s->var_name == func_name) {
    diag.Error(s->range.start,
               std::format("declaration of '{}' conflicts with function name",
                           func_name),
               Subclause("13.4.1"));
  }
}

struct FunctionBodyScope {
  bool is_void = false;
  bool is_constructor = false;
  std::string_view func_name;
  const SubroutineNames& names;
  bool in_production_code_block = false;
  bool in_fork = false;
};

static void CheckFuncBodyReturn(const Stmt* s, const FunctionBodyScope& scope,
                                DiagEngine& diag) {
  if (s->kind != StmtKind::kReturn || s->expr == nullptr ||
      scope.in_production_code_block) {
    return;
  }
  if (scope.is_void) {
    diag.Error(s->range.start, "void function returns a value",
               Subclause("13.4.1"));
  }
  if (scope.is_constructor) {
    diag.Error(s->range.start, "constructor returns a value", Subclause("8.7"));
  }
}

static void ReportTaskEnable(const Stmt& s, DiagEngine& diag) {
  diag.ErrorOnce(s.range.start, "function cannot enable a task",
                 Subclause("13.4"));
}

static void CheckFuncBodyStmtSelf(const Stmt* s, const FunctionBodyScope& scope,
                                  DiagEngine& diag) {
  CheckFuncBodyReturn(s, scope, diag);
  if (s->kind == StmtKind::kFork && s->join_kind != TokenKind::kKwJoinNone) {
    diag.Error(s->range.start,
               "only fork/join_none is permitted inside a function",
               Subclause("13.4"));
  }

  CheckFuncBodyTimeControl(s, diag);

  if (scope.names.EnablesTask(s)) ReportTaskEnable(*s, diag);

  CheckFuncBodyVarDecl(s, scope.func_name, diag);

  CheckProceduralAssignTarget(*s, diag);

  if (s->kind == StmtKind::kFork && !scope.in_fork) {
    for (auto* sub : s->fork_stmts)
      CheckNoReturnInFork(sub, scope.in_production_code_block, diag);
  }
}

static void CheckFuncBodyStmt(const Stmt* s, const FunctionBodyScope& scope,
                              DiagEngine& diag) {
  if (!s) return;
  CheckFuncBodyStmtSelf(s, scope, diag);

  if (s->kind == StmtKind::kFork && s->join_kind == TokenKind::kKwJoinNone)
    return;

  FunctionBodyScope inner = scope;
  if (s->kind == StmtKind::kRandsequence) inner.in_production_code_block = true;
  if (s->kind == StmtKind::kFork) inner.in_fork = true;
  ForEachChildStmt(
      s, [&](Stmt* const& sub) { CheckFuncBodyStmt(sub, inner, diag); });
}

static void ReportFormalsNamedLikeTheFunction(const ModuleItem* func,
                                              DiagEngine& diag) {
  for (const auto& arg : func->func_args) {
    if (arg.name != func->name) continue;
    diag.Error(func->loc,
               std::format("declaration of '{}' conflicts with function name",
                           func->name),
               Subclause("13.4.1"));
  }
}

void CheckFunctionStatements(const ModuleItem* func,
                             const SubroutineNameScope& where,
                             DiagEngine& diag) {
  ReportFormalsNamedLikeTheFunction(func, diag);
  const SubroutineNameScope kWhere = InMethodClass(where, *func);
  const SubroutineNames kNames(kWhere, func);
  const FunctionBodyScope kScope{
      .is_void = func->return_type.kind == DataTypeKind::kVoid,
      .is_constructor = func->name == "new",
      .func_name = func->name,
      .names = kNames};
  for (const Stmt* s : func->func_body_stmts)
    CheckFuncBodyStmt(s, kScope, diag);
}

static void ReportTaskEnablesUnder(const Stmt* s, const SubroutineNames& names,
                                   DiagEngine& diag) {
  if (s == nullptr) return;
  if (names.EnablesTask(s)) ReportTaskEnable(*s, diag);
  if (s->kind == StmtKind::kFork && s->join_kind == TokenKind::kKwJoinNone) {
    return;
  }
  ForEachChildStmt(
      s, [&](const Stmt* sub) { ReportTaskEnablesUnder(sub, names, diag); });
}

void ReportTaskEnablesOnce(const ModuleItem& func,
                           const SubroutineNameScope& where, DiagEngine& diag) {
  const SubroutineNameScope kWhere = InMethodClass(where, func);
  const SubroutineNames kNames(kWhere, &func);
  for (const Stmt* s : func.func_body_stmts) {
    ReportTaskEnablesUnder(s, kNames, diag);
  }
}

static bool ExprRefsAutoVar(
    const Expr* e, const std::unordered_set<std::string_view>& auto_vars);

static bool AnyChildExprRefsAutoVar(
    const Expr* e, const std::unordered_set<std::string_view>& auto_vars) {
  const Expr* const kOperand =
      e->kind == ExprKind::kMemberAccess ? nullptr : e->rhs;
  const Expr* const kChildren[] = {
      e->lhs,       kOperand,        e->base,        e->index,
      e->index_end, e->condition,    e->true_expr,   e->false_expr,
      e->with_expr, e->stream_range, e->repeat_count};
  for (const Expr* child : kChildren)
    if (ExprRefsAutoVar(child, auto_vars)) return true;
  for (auto* a : e->args)
    if (ExprRefsAutoVar(a, auto_vars)) return true;
  for (auto* el : e->elements)
    if (ExprRefsAutoVar(el, auto_vars)) return true;
  return false;
}

static bool ExprRefsAutoVar(
    const Expr* e, const std::unordered_set<std::string_view>& auto_vars) {
  if (!e) return false;
  if (e->kind == ExprKind::kIdentifier && e->scope_prefix.empty() &&
      auto_vars.count(e->text) != 0)
    return true;
  return AnyChildExprRefsAutoVar(e, auto_vars);
}

static bool ContAssignWritesAutoVar(
    const Expr* target, const std::unordered_set<std::string_view>& auto_vars) {
  if (target->kind == ExprKind::kConcatenation) {
    return std::ranges::any_of(target->elements, [&](const Expr* part) {
      return ContAssignWritesAutoVar(part, auto_vars);
    });
  }
  return target->kind == ExprKind::kIdentifier &&
         ExprRefsAutoVar(target, auto_vars);
}

static void CheckNbaEventControlForAutoVar(
    const Stmt* s, const std::unordered_set<std::string_view>& auto_vars,
    const AutoVarRule& rule, DiagEngine& diag) {
  bool in_event_control = ExprRefsAutoVar(s->repeat_event_count, auto_vars);
  for (const auto& ev : s->events) {
    if (ExprRefsAutoVar(ev.signal, auto_vars) ||
        ExprRefsAutoVar(ev.iff_condition, auto_vars)) {
      in_event_control = true;
    }
  }
  if (in_event_control) {
    diag.Error(s->range.start,
               std::format("{} in intra-assignment event control of "
                           "nonblocking assignment",
                           rule.variable),
               rule.subclause);
  }
}

static bool IsTracingSystemTask(std::string_view name) {
  if (name == "$dumpvars") return true;
  name.remove_prefix(name.starts_with("$f") ? 2 : 1);
  return name == "monitor" || name == "monitorb" || name == "monitoro" ||
         name == "monitorh";
}

static void CheckTaskBodyMonitorTrace(
    const Stmt* s, const std::unordered_set<std::string_view>& auto_vars,
    const AutoVarRule& rule, DiagEngine& diag) {
  if (s->kind != StmtKind::kExprStmt ||
      s->expr->kind != ExprKind::kSystemCall ||
      !IsTracingSystemTask(s->expr->callee))
    return;
  for (auto* a : s->expr->args) {
    if (ExprRefsAutoVar(a, auto_vars)) {
      diag.Error(s->range.start,
                 std::format("{} traced by system task", rule.variable),
                 rule.subclause);
      break;
    }
  }
}

static void CheckTaskBodyContAssign(
    const Stmt* s, const std::unordered_set<std::string_view>& auto_vars,
    const AutoVarRule& rule, DiagEngine& diag) {
  if (s->kind == StmtKind::kForce || s->kind == StmtKind::kAssign) {
    if (ContAssignWritesAutoVar(s->lhs, auto_vars) ||
        ExprRefsAutoVar(s->rhs, auto_vars)) {
      diag.Error(
          s->range.start,
          std::format("{} in procedural continuous assignment", rule.variable),
          rule.subclause);
    }
  }
  CheckProceduralAssignTarget(*s, diag);
}

struct TaskBodyScope {
  const std::unordered_set<std::string_view>& auto_vars;
  const AutoVarRule& rule;
  bool in_production_code_block = false;
  bool in_fork = false;
};

static void CheckTaskBodyStmtSelf(const Stmt* s, const TaskBodyScope& scope,
                                  DiagEngine& diag) {
  if (s->kind == StmtKind::kReturn && s->expr &&
      !scope.in_production_code_block) {
    diag.Error(s->range.start, "task returns a value", Subclause("13.3"));
  }

  if (s->kind == StmtKind::kNonblockingAssign)
    CheckNbaEventControlForAutoVar(s, scope.auto_vars, scope.rule, diag);
  CheckTaskBodyMonitorTrace(s, scope.auto_vars, scope.rule, diag);
  CheckTaskBodyContAssign(s, scope.auto_vars, scope.rule, diag);

  if (s->kind == StmtKind::kFork && !scope.in_fork) {
    for (auto* sub : s->fork_stmts)
      CheckNoReturnInFork(sub, scope.in_production_code_block, diag);
  }
}

static void CheckTaskBodyStmt(const Stmt* s, const TaskBodyScope& scope,
                              DiagEngine& diag) {
  if (!s) return;
  CheckTaskBodyStmtSelf(s, scope, diag);
  TaskBodyScope inner = scope;
  if (s->kind == StmtKind::kRandsequence) inner.in_production_code_block = true;
  if (s->kind == StmtKind::kFork) inner.in_fork = true;
  ForEachChildStmt(
      s, [&](Stmt* const& sub) { CheckTaskBodyStmt(sub, inner, diag); });
}

static void CollectAutoVarNames(const Stmt* s, bool task_is_auto,
                                std::unordered_set<std::string_view>& out) {
  if (!s) return;
  if (s->kind == StmtKind::kVarDecl && !s->var_name.empty()) {
    if ((task_is_auto && !s->var_is_static) ||
        (!task_is_auto && s->var_is_automatic)) {
      out.insert(s->var_name);
    }
  }
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    CollectAutoVarNames(sub, task_is_auto, out);
  });
}

static void ValidateFunctionArgDecls(
    const ModuleItem* item, const TypedefMap& typedefs,
    const std::unordered_set<std::string_view>& class_names, DiagEngine& diag) {
  for (const auto& arg : item->func_args) {
    if (arg.data_type.kind == DataTypeKind::kNamed &&
        arg.data_type.type_name == "weak_reference" &&
        !arg.data_type.type_params.empty()) {
      const auto& tp = arg.data_type.type_params[0];
      if (!WeakRefTypeParamNamesClass(tp, typedefs, class_names)) {
        diag.Error(item->loc,
                   "weak_reference needs a class type as its type parameter",
                   Subclause("8.30.1"));
      }
    }
    if (arg.default_value && !item->is_ansi_ports) {
      diag.Error(item->loc,
                 std::format("default argument values are only allowed with "
                             "ANSI-style port declarations for '{}'",
                             arg.name),
                 Subclause("13.5.3"));
    }
  }
}

static void ValidateRefArgsInForkBlocks(const ModuleItem* item,
                                        DiagEngine& diag) {
  std::unordered_set<std::string_view> ref_names;
  for (const auto& arg : item->func_args) {
    if (arg.direction == Direction::kRef && !arg.is_ref_static) {
      ref_names.insert(arg.name);
    }
  }
  if (!ref_names.empty()) {
    for (auto* s : item->func_body_stmts)
      CheckRefArgsInForkBlocks(s, ref_names, false, diag);
  }
}

static void ValidateTaskBody(const ModuleItem* item, bool is_auto,
                             DiagEngine& diag) {
  std::unordered_set<std::string_view> auto_vars;
  if (is_auto) {
    for (const auto& arg : item->func_args) {
      auto_vars.insert(arg.name);
    }
  }
  for (auto* s : item->func_body_stmts) {
    CollectAutoVarNames(s, is_auto, auto_vars);
  }
  const AutoVarRule& rule =
      is_auto ? kAutomaticTaskVar : kAutomaticVarInStaticScope;
  TaskBodyScope scope{.auto_vars = auto_vars, .rule = rule};
  for (auto* s : item->func_body_stmts) {
    CheckTaskBodyStmt(s, scope, diag);
  }
}

void Elaborator::ValidateFunctionBody(const ModuleItem* item,
                                      const SubroutineNameScope& where,
                                      bool is_class_method) {
  ValidateRefLifetime(item, diag_);

  ValidateConstRefWriteProtection(item, diag_);

  ValidateFunctionArgDecls(item, typedefs_, class_names_, diag_);

  ValidateRefArgsInForkBlocks(item, diag_);

  std::unordered_set<std::string_view> formals;
  for (const auto& arg : item->func_args) formals.insert(arg.name);
  CheckBlockNameSpace(item->func_body_stmts, std::move(formals), diag_);
  for (auto* s : item->func_body_stmts) CheckNestedBlockNameSpaces(s, diag_);

  if (item->kind == ModuleItemKind::kTaskDecl) {
    ValidateTaskBody(item, item->is_automatic || is_class_method, diag_);
    return;
  }
  if (item->kind != ModuleItemKind::kFunctionDecl) return;
  CheckFunctionStatements(item, where, diag_);
}

static void CheckAutoVarWritesInProc(
    const Stmt* s, const std::unordered_set<std::string_view>& auto_vars,
    DiagEngine& diag) {
  if (!s) return;
  if (s->kind == StmtKind::kForce || s->kind == StmtKind::kAssign) {
    if (ContAssignWritesAutoVar(s->lhs, auto_vars)) {
      diag.Error(s->range.start,
                 "automatic block variable in procedural continuous assignment",
                 Subclause("6.21"));
    }
  }
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    CheckAutoVarWritesInProc(sub, auto_vars, diag);
  });
}

static void ReportImplicitlyStaticInit(const Stmt* s, DiagEngine& diag) {
  if (s == nullptr || s->kind == StmtKind::kRandsequence) return;
  if (s->kind == StmtKind::kVarDecl && s->var_init != nullptr &&
      !s->var_is_static && !s->var_is_automatic && !s->var_is_param) {
    diag.Error(s->range.start,
               std::format("variable '{}' declared with an initializer in a "
                           "static block, task or function must be declared "
                           "static or automatic",
                           s->var_name),
               Subclause("6.21"));
  }
  ForEachChildStmt(
      s, [&](Stmt* const& sub) { ReportImplicitlyStaticInit(sub, diag); });
}

static void ReportImplicitlyStaticInitsOfItem(const ModuleItem* item,
                                              bool scope_is_automatic,
                                              DiagEngine& diag) {
  if (IsProceduralItemKind(item->kind)) {
    if (!scope_is_automatic) ReportImplicitlyStaticInit(item->body, diag);
    return;
  }
  if (item->kind != ModuleItemKind::kTaskDecl &&
      item->kind != ModuleItemKind::kFunctionDecl)
    return;
  if (!item->method_class.empty()) return;
  if (item->is_automatic || (scope_is_automatic && !item->is_static)) return;
  for (const auto* s : item->func_body_stmts)
    ReportImplicitlyStaticInit(s, diag);
}

static void ValidateAutomaticVarRulesOfItems(
    const std::vector<ModuleItem*>& items, bool module_is_automatic,
    DiagEngine& diag);

static void ValidateAutomaticVarRulesOfGenerate(const ModuleItem* item,
                                                bool module_is_automatic,
                                                DiagEngine& diag) {
  switch (item->kind) {
    case ModuleItemKind::kGenerateIf:
      ValidateAutomaticVarRulesOfItems(item->gen_body, module_is_automatic,
                                       diag);
      if (item->gen_else != nullptr)
        ValidateAutomaticVarRulesOfGenerate(item->gen_else, module_is_automatic,
                                            diag);
      return;
    case ModuleItemKind::kGenerateFor:
      ValidateAutomaticVarRulesOfItems(item->gen_body, module_is_automatic,
                                       diag);
      return;
    case ModuleItemKind::kGenerateCase:
      for (const auto& ci : item->gen_case_items)
        ValidateAutomaticVarRulesOfItems(ci.body, module_is_automatic, diag);
      return;
    default:
      return;
  }
}

static void ValidateAutomaticVarRulesOfItems(
    const std::vector<ModuleItem*>& items, bool module_is_automatic,
    DiagEngine& diag) {
  for (const auto* item : items) {
    ReportImplicitlyStaticInitsOfItem(item, module_is_automatic, diag);
    ValidateAutomaticVarRulesOfGenerate(item, module_is_automatic, diag);
    bool is_proc = IsProceduralItemKind(item->kind);
    if (!is_proc) continue;
    std::unordered_set<std::string_view> auto_vars;
    CollectAutoVarNames(item->body, false, auto_vars);
    if (auto_vars.empty()) continue;
    CheckAutoVarWritesInProc(item->body, auto_vars, diag);
  }
}

void Elaborator::ValidateAutomaticVarProcWrites(const ModuleDecl* decl) {
  ValidateAutomaticVarRulesOfItems(decl->items, decl->is_automatic, diag_);
}

void Elaborator::ValidatePathsToLocalVariables(const ModuleDecl* decl) {
  ReportPathsToUnreachableLocals(*decl, diag_);
}

void ReportPackageSubroutineStaticInits(const PackageDecl* pkg,
                                        DiagEngine& diag) {
  for (const auto* item : pkg->items) {
    if (IsProceduralItemKind(item->kind)) continue;
    ReportImplicitlyStaticInitsOfItem(item, pkg->is_automatic, diag);
  }
}

}  // namespace delta
