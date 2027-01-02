#include "elaborator/called_names.h"

#include <algorithm>
#include <cstddef>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/scoped_array_shape.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

const Expr* NameEnabledBy(const Stmt& stmt) {
  if (stmt.kind != StmtKind::kExprStmt) return nullptr;
  const ExprKind kKind = stmt.expr->kind;
  return kKind == ExprKind::kIdentifier || kKind == ExprKind::kMemberAccess
             ? stmt.expr
             : nullptr;
}

const Expr* CalleeOf(const Expr& expr) {
  return expr.kind == ExprKind::kCall ? expr.lhs : nullptr;
}

bool NamesNoOperand(const Expr& whole, const Expr* part) {
  if (part == CalleeOf(whole)) return !SelectsMember(*part);
  return (whole.kind == ExprKind::kTagged && part == whole.rhs) ||
         (part->kind == ExprKind::kIdentifier &&
          std::ranges::contains(whole.pattern_keys, part));
}

const Expr* ActualGiven(const Expr& call, std::size_t at,
                        std::string_view formal) {
  const std::size_t kPositional = call.args.size() - call.arg_names.size();
  if (at < kPositional) return call.args[at];
  for (std::size_t i = 0; i < call.arg_names.size(); ++i) {
    if (call.arg_names[i] == formal) return call.args[kPositional + i];
  }
  return nullptr;
}

std::unordered_set<std::string_view> BoundIn(const Expr* part,
                                             const Expr& whole) {
  if (whole.kind == ExprKind::kTernary && part == whole.true_expr)
    return MatchesBindingsOf(whole.condition);
  if (whole.op == TokenKind::kAmpAmpAmp && part == whole.rhs)
    return BoundBeside(whole);
  return {};
}

class CalledNameCollector {
 public:
  explicit CalledNameCollector(const ModuleItem* from) : from_(from) {}

  std::vector<CalledName> Take(const ModuleItem& item) {
    DeclareFormals(item);
    WalkExpr(item.init_expr);
    WalkStmt(item.body);
    for (const Stmt* stmt : item.func_body_stmts) WalkStmt(stmt);
    return std::move(found_);
  }

  std::vector<CalledName> TakeFrom(const Expr& expr) {
    WalkExpr(&expr);
    return std::move(found_);
  }

 private:
  struct Local {
    std::string_view name = {};
    const ModuleItem* let = nullptr;
  };

  void Declare(std::string_view name) { locals_.push_back({.name = name}); }

  void DeclareFormals(const ModuleItem& item) {
    for (const FunctionArg& formal : item.func_args) Declare(formal.name);
  }

  void DeclareBy(const Stmt& stmt) {
    if (stmt.kind == StmtKind::kVarDecl) Declare(stmt.var_name);
    if (stmt.kind != StmtKind::kBlockItemDecl) return;
    const ModuleItem& item = *stmt.decl_item;
    locals_.push_back(
        {.name = item.name,
         .let = item.kind == ModuleItemKind::kLetDecl ? &item : nullptr});
  }

  void WalkStmt(const Stmt* stmt) {
    if (stmt == nullptr) return;
    const std::size_t kOuter = locals_.size();
    for (const std::string_view kName : ForHeaderDeclaredNames(stmt))
      Declare(kName);
    for (const std::string_view kName : stmt->foreach_vars) Declare(kName);
    if (const Expr* name = NameEnabledBy(*stmt)) TakeName({.name = name});
    ForEachChildExpr(stmt, [&](const Expr* e) { WalkExpr(e); });
    ForEachChildStmtWithBindings(
        stmt, [&](const Stmt* sub,
                  const std::unordered_set<std::string_view>& bound) {
          WalkBranch(sub, bound);
        });
    locals_.resize(kOuter);
    DeclareBy(*stmt);
  }

  void WalkBranch(const Stmt* stmt,
                  const std::unordered_set<std::string_view>& bound) {
    const std::size_t kOuter = locals_.size();
    for (const std::string_view kName : bound) Declare(kName);
    WalkStmt(stmt);
    if (!bound.empty()) locals_.resize(kOuter);
  }

  void WalkExpr(const Expr* expr) {
    if (expr == nullptr) return;
    if (SelectsMember(*expr)) {
      WalkExpr(expr->lhs);
      return;
    }
    if (expr->kind == ExprKind::kIdentifier ||
        expr->kind == ExprKind::kMemberAccess) {
      if (!expr->is_pattern_binding)
        TakeName({.name = expr, .is_operand = true});
      return;
    }
    const std::size_t kOuter = locals_.size();
    if (const Expr* callee = CalleeOf(*expr))
      TakeName({.name = callee, .call = expr});
    if (expr->with_expr != nullptr) Declare(NameGiven(*expr, 0, "item"));
    ForEachExprChild(expr, [&](const Expr* part) {
      if (part != nullptr && !NamesNoOperand(*expr, part))
        WalkPart(*part, BoundIn(part, *expr));
    });
    locals_.resize(kOuter);
  }

  void WalkPart(const Expr& part,
                const std::unordered_set<std::string_view>& bound) {
    const std::size_t kOuter = locals_.size();
    for (const std::string_view kName : bound) Declare(kName);
    WalkExpr(&part);
    locals_.resize(kOuter);
  }

  void TakeName(CalledName called) {
    std::size_t at = IsBareName(*called.name) ? locals_.size() : 0;
    while (at > 0 && locals_[at - 1].name != called.name->text) --at;
    if (at == 0) {
      called.from = from_;
      found_.push_back(called);
    } else if (locals_[at - 1].let != nullptr) {
      WalkLet(at - 1, called.call);
    }
  }

  void WalkLet(std::size_t at, const Expr* call) {
    const ModuleItem& let = *locals_[at].let;
    std::vector<Local> seen = locals_;
    seen.resize(at);
    locals_.swap(seen);
    for (const Expr* value : OmittedDefaults(call, let)) WalkExpr(value);
    DeclareFormals(let);
    WalkExpr(let.init_expr);
    locals_.swap(seen);
  }

  const ModuleItem* from_;
  std::vector<Local> locals_;
  std::vector<CalledName> found_;
};

}  // namespace

bool SelectsMember(const Expr& name) {
  return name.kind == ExprKind::kMemberAccess && !name.is_scope_resolution;
}

bool IsBareName(const Expr& name) {
  return name.kind == ExprKind::kIdentifier && name.scope_prefix.empty();
}

std::vector<CalledName> CalledNamesIn(const ModuleItem& item,
                                      const ModuleItem* from) {
  return CalledNameCollector(from).Take(item);
}

std::vector<CalledName> CalledNamesOf(const Expr& expr,
                                      const ModuleItem* from) {
  return CalledNameCollector(from).TakeFrom(expr);
}

std::vector<const Expr*> OmittedDefaults(const Expr* call,
                                         const ModuleItem& callee) {
  std::vector<const Expr*> omitted;
  for (std::size_t i = 0; i < callee.func_args.size(); ++i) {
    const FunctionArg& formal = callee.func_args[i];
    const bool kIsGiven =
        call != nullptr && ActualGiven(*call, i, formal.name) != nullptr;
    if (formal.default_value != nullptr && !kIsGiven)
      omitted.push_back(formal.default_value);
  }
  return omitted;
}

}  // namespace delta
