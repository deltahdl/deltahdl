#include "simulator/stream_operand.h"

#include <string>
#include <string_view>

#include "common/arena.h"
#include "parser/ast_expr.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_args_scoped.h"
#include "simulator/eval_function_hier.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"

namespace delta {

static std::string StoredNameOf(const Expr* name, SimContext& ctx) {
  if (name->kind == ExprKind::kIdentifier) return IdentifierLookupKey(name);
  if (name->kind != ExprKind::kMemberAccess || StartsAtAClassMember(name, ctx))
    return {};
  Arena& arena = ctx.GetArena();
  std::string key(ArrayRootKey(name, arena));
  if (ctx.FindVariable(key) != nullptr || !HeadNamesAnInstance(name, ctx))
    return key;
  return EvaluatedHierarchicalPath(name, ctx, arena);
}

static Expr* WithRootNamed(const Expr* operand, std::string_view key,
                           Arena& arena) {
  if (operand->kind == ExprKind::kSelect) {
    auto* select = arena.Create<Expr>(*operand);
    select->base = WithRootNamed(operand->base, key, arena);
    return select;
  }
  auto* name = arena.Create<Expr>();
  name->kind = ExprKind::kIdentifier;
  name->range = operand->range;
  name->text = key;
  name->stream_range = operand->stream_range;
  return name;
}

const Expr* OperandByItsStoredName(const Expr* operand, SimContext& ctx) {
  const Expr* root = operand;
  while (root->kind == ExprKind::kSelect) root = root->base;
  const std::string kKey = StoredNameOf(root, ctx);
  if (kKey == root->text || ctx.FindVariable(kKey) == nullptr) return operand;
  Arena& arena = ctx.GetArena();
  return WithRootNamed(operand, *arena.Create<std::string>(kKey), arena);
}

}  // namespace delta
