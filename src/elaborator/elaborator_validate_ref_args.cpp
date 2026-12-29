#include <cstddef>
#include <format>
#include <string_view>
#include <unordered_map>

#include "common/diagnostic.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/iterator_scope.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct RefDecl {
  const DataType* type = nullptr;
  bool unpacked = false;
  bool automatic = false;
  bool ref_without_static = false;
};

using RefScope = std::unordered_map<std::string_view, RefDecl>;
using FuncDecls = std::unordered_map<std::string_view, const ModuleItem*>;

struct RefBinding {
  const ModuleItem* func;
  const FunctionArg& formal;
  const Expr* actual;
  const Expr* root;
  const RefDecl& decl;
};

const Expr* RootIdentifier(const Expr* e) {
  while (e != nullptr && e->kind == ExprKind::kSelect) e = e->base;
  return e != nullptr && e->kind == ExprKind::kIdentifier ? e : nullptr;
}

bool IsJudgedType(const DataType& t) {
  return t.kind != DataTypeKind::kNamed && EvalTypeWidth(t) > 0;
}

void CheckRefEquivalence(const RefBinding& b, DiagEngine& diag) {
  if (b.actual->kind != ExprKind::kIdentifier || b.decl.unpacked ||
      !b.formal.unpacked_dims.empty())
    return;
  if (!IsJudgedType(b.formal.data_type) || !IsJudgedType(*b.decl.type)) return;
  if (TypesEquivalent(b.formal.data_type, *b.decl.type)) return;
  diag.Error(b.actual->range.start,
             std::format("ref argument '{}' of '{}' is passed '{}', whose data "
                         "type is not equivalent",
                         b.formal.name, b.func->name, b.actual->text),
             Subclause("13.5.2"));
}

void CheckRefPackedSelect(const RefBinding& b, DiagEngine& diag) {
  if (b.actual->kind != ExprKind::kSelect || b.actual->index_end != nullptr ||
      b.actual->base != b.root || b.decl.unpacked)
    return;
  diag.Error(b.actual->range.start,
             std::format("a select of packed '{}' cannot be passed by "
                         "reference to argument '{}' of '{}'",
                         b.root->text, b.formal.name, b.func->name),
             Subclause("13.5.2"));
}

void CheckRefStatic(const RefBinding& b, DiagEngine& diag) {
  if (!b.formal.is_ref_static ||
      (!b.decl.automatic && !b.decl.ref_without_static))
    return;
  diag.Error(b.actual->range.start,
             std::format("ref static argument '{}' of '{}' is passed '{}', "
                         "which has no static lifetime",
                         b.formal.name, b.func->name, b.root->text),
             Subclause("13.5.2"));
}

void CheckRefCall(const Expr* call, const RefScope& scope,
                  const FuncDecls& funcs, DiagEngine& diag) {
  auto it = funcs.find(call->callee);
  if (it == funcs.end()) return;
  const ModuleItem* func = it->second;
  size_t positional = call->args.size() - call->arg_names.size();
  for (size_t i = 0; i < positional && i < func->func_args.size(); ++i) {
    const FunctionArg& formal = func->func_args[i];
    const Expr* root = RootIdentifier(call->args[i]);
    if (formal.direction != Direction::kRef || root == nullptr) continue;
    auto decl = scope.find(root->text);
    if (decl == scope.end()) continue;
    RefBinding b{func, formal, call->args[i], root, decl->second};
    CheckRefEquivalence(b, diag);
    CheckRefPackedSelect(b, diag);
    CheckRefStatic(b, diag);
  }
}

void CheckRefRanges(const Expr* call, const FuncDecls& callees,
                    DiagEngine& diag) {
  const auto kFound = callees.find(call->callee);
  if (kFound == callees.end()) return;
  const ModuleItem* func = kFound->second;
  const size_t kPositional = call->args.size() - call->arg_names.size();
  for (size_t i = 0; i < func->func_args.size(); ++i) {
    const FunctionArg& formal = func->func_args[i];
    if (formal.direction != Direction::kRef) continue;
    const int kAt = ResolveActualArgIndex(call, i, formal.name, kPositional);
    const Expr* actual =
        kAt < 0 ? nullptr : call->args[static_cast<size_t>(kAt)];
    if (actual == nullptr || actual->kind != ExprKind::kSelect ||
        actual->index_end == nullptr)
      continue;
    diag.Error(actual->range.start,
               std::format("a slice or part-select cannot be passed by "
                           "reference to argument '{}' of '{}'",
                           formal.name, func->name),
               Subclause("13.5.2"));
  }
}

struct RefWalk {
  const FuncDecls& funcs;
  const FuncDecls& callees;
  DiagEngine& diag;
};

void WalkRefExpr(const Expr* e, const RefScope& scope, const RefWalk& w) {
  if (e == nullptr) return;
  if (e->kind == ExprKind::kCall) {
    CheckRefCall(e, scope, w.funcs, w.diag);
    CheckRefRanges(e, w.callees, w.diag);
  }
  ForEachExprChild(e, [&](const Expr* child) {
    if (child != e->with_expr) WalkRefExpr(child, scope, w);
  });
  if (e->with_expr == nullptr) return;
  WalkRefExpr(e->with_expr, WithoutIterator(scope, *e), w);
}

void WalkRefStmt(const Stmt* s, RefScope& scope, bool automatic,
                 const RefWalk& w) {
  if (s == nullptr) return;
  if (s->kind == StmtKind::kVarDecl && !s->var_name.empty()) {
    scope[s->var_name] =
        RefDecl{&s->var_decl_type, !s->var_unpacked_dims.empty(),
                (automatic && !s->var_is_static) || s->var_is_automatic, false};
  }
  ForEachChildExpr(s, [&](Expr* const& e) { WalkRefExpr(e, scope, w); });
  ForEachChildStmt(
      s, [&](Stmt* const& sub) { WalkRefStmt(sub, scope, automatic, w); });
}

void WalkRefSubroutine(const ModuleItem* item, RefScope scope,
                       const RefWalk& w) {
  for (const FunctionArg& arg : item->func_args) {
    scope[arg.name] =
        RefDecl{&arg.data_type, !arg.unpacked_dims.empty(), item->is_automatic,
                arg.direction == Direction::kRef && !arg.is_ref_static};
  }
  for (const Stmt* s : item->func_body_stmts)
    WalkRefStmt(s, scope, item->is_automatic, w);
}

}  // namespace

void Elaborator::ValidateRefArgActuals(const ModuleDecl* decl) {
  RefScope module_scope;
  FuncDecls callees = func_decls_;
  for (const ModuleItem* item : decl->items) {
    if (item->kind == ModuleItemKind::kTaskDecl) callees[item->name] = item;
    if (item->kind == ModuleItemKind::kVarDecl && !item->name.empty())
      module_scope[item->name] =
          RefDecl{&item->data_type, !item->unpacked_dims.empty(), false, false};
  }
  const RefWalk kWalk{.funcs = func_decls_, .callees = callees, .diag = diag_};
  for (const ModuleItem* item : decl->items) {
    if (IsProceduralItemKind(item->kind)) {
      RefScope scope = module_scope;
      WalkRefStmt(item->body, scope, false, kWalk);
    } else if ((item->kind == ModuleItemKind::kTaskDecl ||
                item->kind == ModuleItemKind::kFunctionDecl) &&
               item->method_class.empty()) {
      WalkRefSubroutine(item, module_scope, kWalk);
    }
  }
}

}  // namespace delta
