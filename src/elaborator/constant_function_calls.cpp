#include "elaborator/constant_function_calls.h"

#include <algorithm>
#include <string_view>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool IsScopedName(const Expr& e) {
  return e.kind == ExprKind::kIdentifier ||
         (e.kind == ExprKind::kMemberAccess && e.is_scope_resolution);
}

bool PassesValuesBack(const FunctionArg& formal) {
  return formal.direction == Direction::kOutput ||
         formal.direction == Direction::kInout ||
         formal.direction == Direction::kRef;
}

const Expr& RootOf(const Expr& access) {
  const Expr* root = &access;
  while (
      root->kind == ExprKind::kSelect ||
      (root->kind == ExprKind::kMemberAccess && !root->is_scope_resolution)) {
    root = root->kind == ExprKind::kSelect ? root->base : root->lhs;
  }
  return *root;
}

}  // namespace

bool ConstantFunctionCalls::CallsNonConstantFunction(const Expr* e,
                                                     const NameScope& scope) {
  if (e == nullptr) return false;
  if (e->kind == ExprKind::kCall && IsScopedName(*e->lhs)) {
    const ValueSymbol kCalled = scopes_.SymbolNamedBy(*e->lhs, scope);
    if (kCalled.kind == SymbolKind::kFunction && !IsConstant(kCalled)) {
      return true;
    }
  }
  return AnyExprChild(e, [&](const Expr* child) {
    return CallsNonConstantFunction(child, scope);
  });
}

bool ConstantFunctionCalls::IsConstant(const ValueSymbol& function) {
  if (function.function == nullptr) return false;
  const auto [kEntry, kFresh] = judged_.try_emplace(function.function, true);
  if (!kFresh) return kEntry->second;
  const bool kConstant = MeetsTheRules(*function.function, *function.where);
  judged_[function.function] = kConstant;
  return kConstant;
}

bool ConstantFunctionCalls::MeetsTheRules(const ModuleItem& function,
                                          const NameScope& where) {
  if (function.kind == ModuleItemKind::kDpiImport || where.is_generate_block ||
      std::ranges::any_of(function.func_args, PassesValuesBack) ||
      HoldsStatementBarredFromConstantFunctions(function)) {
    return false;
  }
  NameScope locals{&where};
  DeclareResult(function, locals);
  DeclareFormals(function.func_args, locals);
  for (Stmt* stmt : function.func_body_stmts) DeclareLocals(stmt, locals);
  for (auto& [kName, symbol] : locals.names) symbol.is_variable = false;
  return std::ranges::none_of(function.func_args,
                              [&](const FunctionArg& formal) {
                                return ReadsOutside(formal.default_value,
                                                    where);
                              }) &&
         std::ranges::none_of(function.func_body_stmts, [&](const Stmt* stmt) {
           return StatementReadsOutside(stmt, locals);
         });
}

void ConstantFunctionCalls::DeclareLocals(Stmt* stmt, NameScope& locals) {
  if (stmt == nullptr) return;
  scopes_.DeclareStmts({stmt}, locals);
  for (const std::string_view kName : ForHeaderDeclaredNames(stmt)) {
    locals.names.insert_or_assign(kName, ValueSymbol{SymbolKind::kValue});
  }
  for (const std::string_view kName : stmt->foreach_vars) {
    locals.names.insert_or_assign(kName, ValueSymbol{SymbolKind::kValue});
  }
  ForEachChildStmt(stmt, [&](Stmt* sub) { DeclareLocals(sub, locals); });
}

bool ConstantFunctionCalls::StatementReadsOutside(const Stmt* stmt,
                                                  const NameScope& locals) {
  if (stmt == nullptr) return false;
  if (stmt->kind == StmtKind::kExprStmt &&
      stmt->expr->kind == ExprKind::kSystemCall) {
    return std::ranges::any_of(stmt->expr->args, [&](const Expr* arg) {
      return ReadsOutside(arg, locals);
    });
  }
  bool reads = false;
  ForEachChildExpr(
      stmt, [&](const Expr* e) { reads = reads || ReadsOutside(e, locals); });
  ForEachChildStmt(stmt, [&](const Stmt* sub) {
    reads = reads || StatementReadsOutside(sub, locals);
  });
  return reads;
}

bool ConstantFunctionCalls::CallReadsOutside(const Expr& call,
                                             const NameScope& locals) {
  if (IsScopedName(*call.lhs)) {
    const ValueSymbol kCalled = scopes_.SymbolNamedBy(*call.lhs, locals);
    if (kCalled.kind == SymbolKind::kFunction && !IsConstant(kCalled)) {
      return true;
    }
  } else if (ReadsOutside(call.lhs, locals)) {
    return true;
  }
  if (call.with_expr != nullptr) return WithReadsOutside(call, locals);
  return std::ranges::any_of(
      call.args, [&](const Expr* arg) { return ReadsOutside(arg, locals); });
}

bool ConstantFunctionCalls::WithReadsOutside(const Expr& call,
                                             const NameScope& locals) {
  NameScope with{&locals};
  scopes_.DeclareIterator(call, locals, with);
  return ReadsOutside(call.with_expr, with);
}

bool ConstantFunctionCalls::IsNamedThroughTheHierarchy(
    const Expr& access, const NameScope& locals) const {
  const Expr& root = RootOf(access);
  if (root.kind != ExprKind::kIdentifier) return false;
  const SymbolKind kKind = scopes_.SymbolNamedBy(root, locals).kind;
  return kKind != SymbolKind::kData && kKind != SymbolKind::kValue;
}

bool ConstantFunctionCalls::ReadsOutside(const Expr* e,
                                         const NameScope& locals) {
  if (e == nullptr) return false;
  if (IsScopedName(*e)) return scopes_.SymbolNamedBy(*e, locals).is_variable;
  if (e->kind == ExprKind::kCall) return CallReadsOutside(*e, locals);
  if (e->kind == ExprKind::kMemberAccess) {
    return ReadsOutside(e->lhs, locals) ||
           IsNamedThroughTheHierarchy(*e, locals);
  }
  if (e->kind == ExprKind::kSystemCall && !IsConstantSysFunc(e->callee)) {
    return true;
  }
  return AnyExprChild(e, [&](const Expr* child) {
    return !std::ranges::contains(e->pattern_keys, child) &&
           ReadsOutside(child, locals);
  });
}

}  // namespace delta
