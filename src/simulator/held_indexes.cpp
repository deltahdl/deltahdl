#include "simulator/held_indexes.h"

#include "common/types.h"
#include "elaborator/assertion_walk.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/parser_token_skips.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_function_args_scoped.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

static bool MayActWhenRead(const Expr* node, SimContext& ctx) {
  switch (node->kind) {
    case ExprKind::kCall:
    case ExprKind::kSystemCall:
    case ExprKind::kMemberAccess:
      return true;
    case ExprKind::kIdentifier:
      return node->text != "$" &&
             !NameDenotesVariable(IdentifierLookupKey(node), ctx);
    case ExprKind::kUnary:
    case ExprKind::kPostfixUnary:
      return node->op == TokenKind::kPlusPlus ||
             node->op == TokenKind::kMinusMinus;
    case ExprKind::kBinary:
      return node->op == TokenKind::kEq || IsCompoundAssignOp(node->op);
    default:
      return false;
  }
}

void HeldIndexes::Hold(const Expr* select, const Expr* index, Arena& arena) {
  if (ctx_.FindDeferredArgSnapshot(index) != nullptr ||
      !AnySubExpr(index, [this](const Expr* node) {
        return MayActWhenRead(node, ctx_);
      })) {
    return;
  }
  const QueueObject* queue = MentionsDollar(index)
                                 ? FindQueueOfBase(select->base, ctx_, arena)
                                 : nullptr;
  const Logic4Vec kValue = queue != nullptr
                               ? QueueIndexValue(index, *queue, ctx_, arena)
                               : EvalExpr(index, ctx_, arena);
  ctx_.SetDeferredArgSnapshot(index, OwnRhsWords(kValue, arena));
  held_.push_back(index);
}

void HeldIndexes::HoldAlong(const Expr* read, Arena& arena) {
  if (read == nullptr || ctx_.FindDeferredArgSnapshot(read) != nullptr) return;
  if (read->kind == ExprKind::kSelect) {
    HoldAlong(read->base, arena);
    Hold(read, read->index, arena);
    Hold(read, read->index_end, arena);
  } else if (read->kind == ExprKind::kMemberAccess ||
             read->kind == ExprKind::kCall) {
    HoldAlong(read->lhs, arena);
  }
}

void HeldIndexes::Release() {
  for (const Expr* index : held_) ctx_.ClearDeferredArgSnapshot(index);
  held_.clear();
}

}  // namespace delta
