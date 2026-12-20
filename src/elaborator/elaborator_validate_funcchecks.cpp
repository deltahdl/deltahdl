#include <algorithm>
#include <format>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/generate_body_scope.h"
#include "elaborator/rtlir.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

template <typename Match>
static bool BodyContainsStmt(const Stmt* s, Match match) {
  if (!s) return false;
  if (match(s)) return true;
  bool found = false;
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    if (!found) found = BodyContainsStmt(sub, match);
  });
  return found;
}

static bool BodyContainsFork(const Stmt* s) {
  return BodyContainsStmt(
      s, [](const Stmt* n) { return n->kind == StmtKind::kFork; });
}

static bool BodyContainsNonblocking(const Stmt* s) {
  return BodyContainsStmt(
      s, [](const Stmt* n) { return n->kind == StmtKind::kNonblockingAssign; });
}

static bool SchedulesPostReturnEvent(const Stmt* s) {
  switch (s->kind) {
    case StmtKind::kDelay:
    case StmtKind::kCycleDelay:
    case StmtKind::kEventControl:
    case StmtKind::kTimingControl:
    case StmtKind::kWait:
    case StmtKind::kWaitFork:
    case StmtKind::kWaitOrder:
    case StmtKind::kEventTrigger:
    case StmtKind::kNbEventTrigger:
    case StmtKind::kExpect:
      return true;
    default:
      return false;
  }
}

static bool BodyContainsEventScheduling(const Stmt* s) {
  return BodyContainsStmt(s, SchedulesPostReturnEvent);
}

static void CollectLocalEnumConstants(const DataType& type,
                                      std::unordered_set<std::string>& out) {
  ForEachEnumTypeIn(type, [&](std::string_view, const DataType& enumeration) {
    for (const EnumMember& member : enumeration.enum_members) {
      out.insert_range(EnumMemberDeclaredNames(member, {}));
    }
  });
}

static void CollectLocalDeclNames(const Stmt* s,
                                  std::unordered_set<std::string>& out) {
  if (!s) return;
  CollectLocalEnumConstants(s->var_decl_type, out);
  if (s->decl_item != nullptr) {
    CollectLocalEnumConstants(s->decl_item->typedef_type, out);
  }
  if (s->kind == StmtKind::kVarDecl || s->kind == StmtKind::kBlockItemDecl) {
    if (!s->var_name.empty()) out.emplace(s->var_name);
  }
  for (std::string_view name : ForHeaderDeclaredNames(s)) out.emplace(name);
  ForEachChildStmt(s,
                   [&](Stmt* const& sub) { CollectLocalDeclNames(sub, out); });
}

static const Expr* LeftmostIdentifier(const Expr* e) {
  while (e && e->kind == ExprKind::kMemberAccess) e = e->lhs;
  return e;
}

template <typename Name>
static bool IsBuiltinMethodOn(const Expr* call,
                              const std::unordered_set<Name>& names) {
  if (!call || call->kind != ExprKind::kCall) return false;
  if (!call->lhs || call->lhs->kind != ExprKind::kMemberAccess) return false;
  const Expr* root = LeftmostIdentifier(call->lhs);
  if (!root || root->kind != ExprKind::kIdentifier) return false;
  return names.contains(Name(root->text));
}

struct ConstFuncScope {
  const std::unordered_set<std::string_view>& param_names;
  const std::unordered_set<std::string_view>& function_names;
  const std::unordered_map<std::string_view, const ModuleItem*>* func_decls;
  std::unordered_set<std::string_view>* visited;
  DiagEngine& diag;
};

struct ConstFuncBodyCheck {
  std::string_view func_name;
  const std::unordered_set<std::string_view>& param_names;
  const std::unordered_set<std::string_view>& function_names;
  const std::unordered_set<std::string>& local_names;
  const std::unordered_map<std::string_view, const ModuleItem*>* func_decls;
  std::unordered_set<std::string_view>* visited;
  DiagEngine& diag;
  SourceLoc loc;
  bool failed = false;
};

static bool ValidateConstantFunction(const ModuleItem* func, SourceLoc loc,
                                     const ConstFuncScope& scope);

static void WalkConstFuncExpr(const Expr* e, ConstFuncBodyCheck& chk);

static void WalkConstFuncExprChildren(const Expr* e, ConstFuncBodyCheck& chk) {
  WalkConstFuncExpr(e->lhs, chk);
  WalkConstFuncExpr(e->rhs, chk);
  WalkConstFuncExpr(e->condition, chk);
  WalkConstFuncExpr(e->true_expr, chk);
  WalkConstFuncExpr(e->false_expr, chk);
  WalkConstFuncExpr(e->base, chk);
  WalkConstFuncExpr(e->index, chk);
  WalkConstFuncExpr(e->index_end, chk);
  WalkConstFuncExpr(e->repeat_count, chk);
  for (auto* a : e->args) WalkConstFuncExpr(a, chk);
  for (auto* el : e->elements) WalkConstFuncExpr(el, chk);
}

static void CheckConstFuncIdentifier(const Expr* e, ConstFuncBodyCheck& chk) {
  if (e->text == chk.func_name) return;
  if (chk.local_names.contains(std::string(e->text))) return;
  if (chk.param_names.count(e->text)) return;
  if (chk.function_names.count(e->text)) return;
  if (UnitConstFunc(e->text) != nullptr) return;
  chk.diag.Error(
      chk.loc,
      std::format(
          "constant function '{}' references identifier '{}' that is not "
          "a parameter, function name, or local declaration",
          chk.func_name, e->text),
      Subclause("13.4.3"));
  chk.failed = true;
}

static void CheckConstFuncMemberAccess(const Expr* e, ConstFuncBodyCheck& chk) {
  const Expr* root = LeftmostIdentifier(e);
  if (root && root->kind == ExprKind::kIdentifier &&
      !chk.local_names.contains(std::string(root->text)) &&
      !chk.param_names.count(root->text)) {
    chk.diag.Error(
        chk.loc,
        std::format("constant function '{}' uses a hierarchical reference, "
                    "which constant functions are barred from",
                    chk.func_name),
        Subclause("13.4.3"));
    chk.failed = true;
    return;
  }
  WalkConstFuncExprChildren(e, chk);
}

static void CheckConstFuncSystemCall(const Expr* e, ConstFuncBodyCheck& chk) {
  if (!IsConstantSysFunc(e->callee)) {
    chk.diag.Error(
        chk.loc,
        std::format("constant function '{}' calls non-constant system function "
                    "'{}'",
                    chk.func_name, e->callee),
        Subclause("13.4.3"));
    chk.failed = true;
    return;
  }
  WalkConstFuncExprChildren(e, chk);
}

static const ModuleItem* CalledConstFunc(
    const Expr* call,
    const std::unordered_map<std::string_view, const ModuleItem*>& func_decls) {
  if (CallsThroughUnitScope(call)) return UnitConstFunc(call->lhs->text);
  auto it = func_decls.find(call->callee);
  return it != func_decls.end() ? it->second : UnitConstFunc(call->callee);
}

static void CheckConstFuncCall(const Expr* e, ConstFuncBodyCheck& chk) {
  if (IsBuiltinMethodOn(e, chk.local_names) ||
      IsBuiltinMethodOn(e, chk.param_names)) {
    for (auto* a : e->args) WalkConstFuncExpr(a, chk);
    return;
  }
  if (!e->callee.empty() && !chk.function_names.count(e->callee) &&
      e->callee != chk.func_name && UnitConstFunc(e->callee) == nullptr) {
    chk.diag.Error(
        chk.loc,
        std::format(
            "constant function '{}' invokes '{}' which is not a constant "
            "function",
            chk.func_name, e->callee),
        Subclause("13.4.3"));
    chk.failed = true;
    return;
  }
  if (!e->callee.empty() && chk.func_decls && chk.visited &&
      e->callee != chk.func_name && !chk.visited->count(e->callee)) {
    if (const ModuleItem* called = CalledConstFunc(e, *chk.func_decls)) {
      ConstFuncScope scope{chk.param_names, chk.function_names, chk.func_decls,
                           chk.visited, chk.diag};
      if (!ValidateConstantFunction(called, chk.loc, scope)) {
        chk.failed = true;
        return;
      }
    }
  }
  WalkConstFuncExprChildren(e, chk);
}

static void WalkConstFuncExpr(const Expr* e, ConstFuncBodyCheck& chk) {
  if (!e || chk.failed) return;
  switch (e->kind) {
    case ExprKind::kIdentifier:
      CheckConstFuncIdentifier(e, chk);
      return;
    case ExprKind::kMemberAccess:
      CheckConstFuncMemberAccess(e, chk);
      return;
    case ExprKind::kSystemCall:
      CheckConstFuncSystemCall(e, chk);
      return;
    case ExprKind::kCall:
      CheckConstFuncCall(e, chk);
      return;
    default:
      WalkConstFuncExprChildren(e, chk);
      return;
  }
}

static const Expr* StatementFormSystemCall(const Stmt* s) {
  if (s->kind != StmtKind::kExprStmt || !s->expr) return nullptr;
  return s->expr->kind == ExprKind::kSystemCall ? s->expr : nullptr;
}

static void WalkConstFuncStmt(const Stmt* s, ConstFuncBodyCheck& chk) {
  if (!s || chk.failed) return;
  const Expr* sys_call = StatementFormSystemCall(s);
  if (sys_call) {
    for (auto* a : sys_call->args) WalkConstFuncExpr(a, chk);
  }
  ForEachChildExpr(s, [&](Expr* const& e) {
    if (e != sys_call) WalkConstFuncExpr(e, chk);
  });
  ForEachChildStmt(s, [&](Stmt* const& sub) { WalkConstFuncStmt(sub, chk); });
}

static bool ValidateConstFuncArgs(
    const ModuleItem* func, SourceLoc loc,
    const std::unordered_set<std::string_view>& param_names, DiagEngine& diag) {
  ScopeMap default_scope;
  for (auto p : param_names) default_scope[p] = 0;
  for (const auto& arg : func->func_args) {
    if (arg.direction == Direction::kOutput ||
        arg.direction == Direction::kInout ||
        arg.direction == Direction::kRef) {
      diag.Error(loc,
                 std::format("constant function '{}' declares an argument of "
                             "direction {}, which constant functions are "
                             "barred from",
                             func->name,
                             arg.direction == Direction::kOutput  ? "output"
                             : arg.direction == Direction::kInout ? "inout"
                                                                  : "ref"),
                 Subclause("13.4.3"));
      return false;
    }
    if (arg.default_value &&
        !IsConstantExpr(arg.default_value, default_scope)) {
      diag.Error(
          loc,
          std::format(
              "constant function '{}' default value for argument '{}' is not "
              "a constant expression",
              func->name, arg.name),
          Subclause("13.4.3"));
      return false;
    }
  }
  return true;
}

static bool ValidateConstFuncBodyContent(const ModuleItem* func, SourceLoc loc,
                                         DiagEngine& diag) {
  for (auto* s : func->func_body_stmts) {
    if (BodyContainsFork(s)) {
      diag.Error(loc,
                 std::format("constant function '{}' uses fork, which "
                             "constant functions are barred from",
                             func->name),
                 Subclause("13.4.3"));
      return false;
    }
    if (BodyContainsNonblocking(s)) {
      diag.Error(loc,
                 std::format("constant function '{}' shall not contain "
                             "nonblocking assignments",
                             func->name),
                 Subclause("13.4.3"));
      return false;
    }
    if (BodyContainsEventScheduling(s)) {
      diag.Error(loc,
                 std::format(
                     "constant function '{}' schedules an event that would run "
                     "once it has returned, which constant functions are "
                     "barred from",
                     func->name),
                 Subclause("13.4.3"));
      return false;
    }
  }
  return true;
}

static std::unordered_set<std::string> CollectConstFuncLocalNames(
    const ModuleItem* func) {
  std::unordered_set<std::string> local_names;
  for (const auto& arg : func->func_args) local_names.emplace(arg.name);
  local_names.emplace(func->name);
  for (auto* s : func->func_body_stmts) CollectLocalDeclNames(s, local_names);
  return local_names;
}

static bool CheckConstFuncBody(
    const ModuleItem* func, SourceLoc loc, const ConstFuncScope& scope,
    const std::unordered_set<std::string>& local_names) {
  ConstFuncBodyCheck chk{func->name,
                         scope.param_names,
                         scope.function_names,
                         local_names,
                         scope.func_decls,
                         scope.visited,
                         scope.diag,
                         loc,
                         false};
  for (auto* s : func->func_body_stmts) WalkConstFuncStmt(s, chk);
  return !chk.failed;
}

static bool ExprCallsSubroutine(const Expr* e) {
  if (e == nullptr) return false;
  return e->kind == ExprKind::kCall || AnyExprChild(e, ExprCallsSubroutine);
}

static bool StmtCallsInLocalParam(const Stmt* s) {
  if (s == nullptr) return false;
  if (s->kind == StmtKind::kVarDecl && s->var_is_param &&
      ExprCallsSubroutine(s->var_init))
    return true;
  bool found = false;
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    found = found || StmtCallsInLocalParam(sub);
  });
  return found;
}

bool HoldsStatementBarredFromConstantFunctions(const ModuleItem& function) {
  return std::ranges::any_of(function.func_body_stmts, [](const Stmt* s) {
    return BodyContainsFork(s) || BodyContainsNonblocking(s) ||
           BodyContainsEventScheduling(s) || StmtCallsInLocalParam(s);
  });
}

static bool CheckNoCallInLocalParams(const ModuleItem* func, SourceLoc loc,
                                     DiagEngine& diag) {
  for (const Stmt* s : func->func_body_stmts) {
    if (!StmtCallsInLocalParam(s)) continue;
    diag.Error(loc,
               std::format("constant function '{}' calls a function in a "
                           "local parameter's initializer",
                           func->name),
               Subclause("13.4.3"));
    return false;
  }
  return true;
}

static bool ValidateConstantFunction(const ModuleItem* func, SourceLoc loc,
                                     const ConstFuncScope& scope) {
  if (scope.visited && !func->name.empty()) {
    if (!scope.visited->insert(func->name).second) return true;
  }
  if (!ValidateConstFuncArgs(func, loc, scope.param_names, scope.diag))
    return false;
  if (!ValidateConstFuncBodyContent(func, loc, scope.diag)) return false;
  if (!CheckNoCallInLocalParams(func, loc, scope.diag)) return false;

  std::unordered_set<std::string> local_names =
      CollectConstFuncLocalNames(func);
  return CheckConstFuncBody(func, loc, scope, local_names);
}

struct ConstFuncCallCtx {
  const std::unordered_map<std::string_view, const ModuleItem*>& func_decls;
  const std::unordered_set<std::string_view>& param_names;
  const std::unordered_set<std::string_view>& function_names;
  const std::unordered_set<std::string_view>& dpi_import_names;
  const std::unordered_set<std::string_view>& instance_names;
  const RtlirModule& mod;
  DiagEngine& diag;
  Arena& arena;
  const ScopeMap* constants;
  const std::unordered_set<std::string_view>* gen_funcs;
};

static const Expr* InstancePathRoot(const Expr* e) {
  while ((e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution) ||
         e->kind == ExprKind::kSelect) {
    e = e->kind == ExprKind::kSelect ? e->base : e->lhs;
  }
  return e;
}

static std::string InstancePathText(const Expr* e) {
  if (e->kind == ExprKind::kMemberAccess)
    return InstancePathText(e->lhs) + "." + std::string(e->rhs->text);
  if (e->kind == ExprKind::kSelect) {
    const bool kNamedIndex =
        e->index != nullptr && (e->index->kind == ExprKind::kIntegerLiteral ||
                                e->index->kind == ExprKind::kIdentifier);
    return InstancePathText(e->base) + "[" +
           (kNamedIndex ? std::string(e->index->text) : std::string("...")) +
           "]";
  }
  return std::string(e->text);
}

static void ReportCallIntoAnInstance(const Expr* call, SourceLoc loc,
                                     const ConstFuncCallCtx& ctx) {
  const Expr* name = call->lhs;
  if (name == nullptr || name->kind != ExprKind::kMemberAccess ||
      name->is_scope_resolution)
    return;
  const Expr* root = InstancePathRoot(name);
  if (root->kind != ExprKind::kIdentifier ||
      !ctx.instance_names.contains(root->text))
    return;
  ctx.diag.Error(loc,
                 std::format("call of '{}' is not a constant function call, "
                             "since its function is declared in another "
                             "design element",
                             InstancePathText(name)),
                 Subclause("13.4.3"));
}

static void CheckConstFuncCallArgs(const Expr* expr, SourceLoc loc,
                                   const ConstFuncCallCtx& ctx) {
  for (auto* a : expr->args) {
    if (a && !IsConstantExpr(a, *ctx.constants)) {
      ctx.diag.Error(
          loc,
          std::format("constant function call '{}' has a non-constant argument",
                      expr->callee),
          Subclause("13.4.3"));
      break;
    }
  }
}

static void ValidateConstFuncCallNode(const Expr* expr, SourceLoc loc,
                                      const ConstFuncCallCtx& ctx) {
  if (ctx.gen_funcs != nullptr && ctx.gen_funcs->contains(expr->callee)) {
    ctx.diag.Error(loc,
                   std::format("function '{}' is declared inside a generate "
                               "block and is no constant function",
                               expr->callee),
                   Subclause("13.4.3"));
    return;
  }
  if (ctx.dpi_import_names.count(expr->callee)) {
    ctx.diag.Error(
        loc,
        std::format("DPI import '{}' shall not be used as a constant function",
                    expr->callee),
        Subclause("13.4.3"));
    return;
  }
  const ModuleItem* called = CalledConstFunc(expr, ctx.func_decls);
  if (called == nullptr) return;
  std::unordered_set<std::string_view> visited;
  ConstFuncScope scope{ctx.param_names, ctx.function_names, &ctx.func_decls,
                       &visited, ctx.diag};
  ValidateConstantFunction(called, loc, scope);
  CheckConstFuncCallArgs(expr, loc, ctx);
}

static void ValidateConstantFuncCallsInExpr(const Expr* expr, SourceLoc loc,
                                            const ConstFuncCallCtx& ctx) {
  if (!expr || expr->kind == ExprKind::kTypeRef) return;
  if (expr->kind == ExprKind::kCall && !expr->callee.empty()) {
    ValidateConstFuncCallNode(expr, loc, ctx);
  } else if (expr->kind == ExprKind::kCall) {
    ReportCallIntoAnInstance(expr, loc, ctx);
  }
  ValidateConstantFuncCallsInExpr(expr->lhs, loc, ctx);
  ValidateConstantFuncCallsInExpr(expr->rhs, loc, ctx);
  ValidateConstantFuncCallsInExpr(expr->condition, loc, ctx);
  ValidateConstantFuncCallsInExpr(expr->true_expr, loc, ctx);
  ValidateConstantFuncCallsInExpr(expr->false_expr, loc, ctx);
  ValidateConstantFuncCallsInExpr(expr->base, loc, ctx);
  ValidateConstantFuncCallsInExpr(expr->index, loc, ctx);
  ValidateConstantFuncCallsInExpr(expr->index_end, loc, ctx);
  ValidateConstantFuncCallsInExpr(expr->repeat_count, loc, ctx);
  for (auto* arg : expr->args) ValidateConstantFuncCallsInExpr(arg, loc, ctx);
  for (auto* elem : expr->elements)
    ValidateConstantFuncCallsInExpr(elem, loc, ctx);
}

static void ValidateConstFuncCallsInItems(const std::vector<ModuleItem*>& items,
                                          const ConstFuncCallCtx& ctx);

static ScopeMap WithConstantsOfBlock(const std::vector<ModuleItem*>& items,
                                     ScopeMap constants, Arena& arena) {
  for (const auto* item : items) {
    constants.erase(item->name);
    if (item->kind == ModuleItemKind::kParamDecl) {
      constants[item->name] =
          ConstEvalInt(item->init_expr, constants).value_or(0);
    }
    BindEnumConstantsOfItem(item, constants, arena);
  }
  return constants;
}

static void ValidateConstFuncCallsInBlock(const std::vector<ModuleItem*>& items,
                                          const ConstFuncCallCtx& ctx) {
  std::unordered_set<std::string_view> gen_funcs;
  if (ctx.gen_funcs != nullptr) gen_funcs = *ctx.gen_funcs;
  for (const auto* item : items) {
    if (item->kind == ModuleItemKind::kFunctionDecl)
      gen_funcs.insert(item->name);
  }
  const ScopeMap kConstants =
      WithConstantsOfBlock(items, *ctx.constants, ctx.arena);
  ConstFuncCallCtx inner = ctx;
  inner.gen_funcs = &gen_funcs;
  inner.constants = &kConstants;
  GenerateBodyScope body(items, ctx.mod);
  for (const auto* item : items) body.Declare(*item);
  ValidateConstFuncCallsInItems(items, inner);
}

static ScopeMap WithGenvarOf(const ModuleItem& item, ScopeMap constants) {
  if (item.kind == ModuleItemKind::kGenerateFor && item.gen_init != nullptr &&
      item.gen_init->lhs != nullptr)
    constants[item.gen_init->lhs->text] = 0;
  return constants;
}

static void ValidateConstFuncCallsInGenerate(const ModuleItem* item,
                                             const ConstFuncCallCtx& ctx) {
  const ScopeMap kLoopConstants = WithGenvarOf(*item, *ctx.constants);
  ConstFuncCallCtx loop = ctx;
  loop.constants = &kLoopConstants;
  if (item->gen_init != nullptr)
    ValidateConstantFuncCallsInExpr(item->gen_init->rhs, item->loc, ctx);
  ValidateConstantFuncCallsInExpr(item->gen_cond, item->loc, loop);
  if (item->gen_step != nullptr)
    ValidateConstantFuncCallsInExpr(item->gen_step->rhs, item->loc, loop);
  ValidateConstFuncCallsInBlock(item->gen_body, loop);
  if (item->gen_else != nullptr)
    ValidateConstFuncCallsInGenerate(item->gen_else, ctx);
  for (const auto& ci : item->gen_case_items) {
    for (const Expr* value : ci.patterns)
      ValidateConstantFuncCallsInExpr(value, value->range.start, ctx);
    ValidateConstFuncCallsInBlock(ci.body, ctx);
  }
}

static void ValidateConstFuncCallsInItems(const std::vector<ModuleItem*>& items,
                                          const ConstFuncCallCtx& ctx) {
  for (const auto* item : items) {
    if (item->kind == ModuleItemKind::kParamDecl && item->init_expr) {
      ValidateConstantFuncCallsInExpr(item->init_expr, item->loc, ctx);
      continue;
    }
    if (item->kind == ModuleItemKind::kGenerateIf ||
        item->kind == ModuleItemKind::kGenerateCase ||
        item->kind == ModuleItemKind::kGenerateFor) {
      ValidateConstFuncCallsInGenerate(item, ctx);
    }
  }
}

static void HideNamesOf(const ModuleDecl& decl, ScopeMap& constants) {
  for (const PortDecl& port : decl.ports) constants.erase(port.name);
  for (const ModuleItem* item : decl.items) constants.erase(item->name);
}

static std::unordered_set<std::string_view> InstanceNamesOf(
    const ModuleDecl& decl) {
  std::unordered_set<std::string_view> names;
  for (const auto* item : decl.items) {
    if (item->kind == ModuleItemKind::kModuleInst)
      names.insert(item->inst_name);
  }
  return names;
}

bool Elaborator::IsConstantFunction(const ModuleItem* func,
                                    const ScopeMap& constants) {
  std::unordered_set<std::string_view> param_names;
  for (const auto& [kName, k_] : constants) param_names.insert(kName);
  param_names.insert(specparam_names_.begin(), specparam_names_.end());
  std::unordered_set<std::string_view> function_names;
  for (const auto& [kFname, k_] : func_decls_) function_names.insert(kFname);
  std::unordered_set<std::string_view> visited;
  DiagEngine trial(diag_.Sources());
  trial.SetQuiet(true);
  const ConstFuncScope kScope{param_names, function_names, &func_decls_,
                              &visited, trial};
  return ValidateConstantFunction(func, func->loc, kScope);
}

void Elaborator::ValidateConstantFunctionCalls(const ModuleDecl* decl,
                                               const RtlirModule* mod) {
  std::unordered_set<std::string_view> param_names;
  for (const auto& [kPname, k_] : decl->params) param_names.insert(kPname);
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kParamDecl && !item->name.empty())
      param_names.insert(item->name);
  }
  param_names.insert(specparam_names_.begin(), specparam_names_.end());

  std::unordered_set<std::string_view> function_names;
  for (const auto& [kFname, k_] : func_decls_) function_names.insert(kFname);

  std::unordered_set<std::string_view> dpi_import_names;
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kDpiImport && !item->name.empty())
      dpi_import_names.insert(item->name);
  }

  const std::unordered_set<std::string_view> kInstanceNames =
      InstanceNamesOf(*decl);

  ScopeMap constants = UnitParamScope();
  HideNamesOf(*decl, constants);
  BindModuleConstants(*mod, {}, constants);
  for (std::string_view name : param_names) constants.try_emplace(name, 0);

  ConstFuncCallCtx ctx{.func_decls = func_decls_,
                       .param_names = param_names,
                       .function_names = function_names,
                       .dpi_import_names = dpi_import_names,
                       .instance_names = kInstanceNames,
                       .mod = *mod,
                       .diag = diag_,
                       .arena = arena_,
                       .constants = &constants,
                       .gen_funcs = nullptr};

  for (const auto& [kName, kDefaultExpr] : decl->params) {
    if (kDefaultExpr) {
      ValidateConstantFuncCallsInExpr(kDefaultExpr, decl->range.start, ctx);
    }
  }
  ValidateConstFuncCallsInItems(decl->items, ctx);
}

}  // namespace delta
