#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/evaluation.h"
#include "simulator/evaluation_internal.h"
#include "simulator/pattern_match.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

Logic4Vec MergedConditionalElement(const Logic4Vec& t, const Logic4Vec& e,
                                   const Variable& dst, Arena& arena) {
  const Logic4Vec kThen = ValueHeldBy(dst, dst.is_real, t, arena);
  const Logic4Vec kElse = ValueHeldBy(dst, dst.is_real, e, arena);
  bool same = kThen.width == kElse.width;
  for (uint32_t w = 0; w < kThen.nwords && same; ++w)
    same = kThen.words[w].aval == kElse.words[w].aval &&
           kThen.words[w].bval == kElse.words[w].bval;
  if (same) return OwnRhsWords(kThen, arena);
  return dst.is_4state ? MakeAllX(arena, dst.value.width)
                       : MakeLogic4VecVal(arena, dst.value.width, 0);
}

namespace {

bool LogicallyEqual(const Logic4Vec& a, const Logic4Vec& b) {
  return !HasUnknownBits(a) && !HasUnknownBits(b) && a.SameValueAs(b);
}

bool SameElements(const QueueObject& a, const QueueObject& b, Arena& arena);

bool SameElementAt(const QueueObject& a, const QueueObject& b, size_t pos,
                   Arena& arena) {
  if (!a.elements_are_queues)
    return LogicallyEqual(a.elements[pos], b.elements[pos]);
  return SameElements(*ElementQueueOrDefault(a, pos, arena),
                      *ElementQueueOrDefault(b, pos, arena), arena);
}

bool SameElements(const QueueObject& a, const QueueObject& b, Arena& arena) {
  if (a.elements.size() != b.elements.size()) return false;
  for (size_t i = 0; i < a.elements.size(); ++i) {
    if (!SameElementAt(a, b, i, arena)) return false;
  }
  return true;
}

void AssignMergedQueues(QueueObject* dst, const QueueObject& a,
                        const QueueObject& b, Arena& arena) {
  if (a.elements.size() != b.elements.size()) {
    dst->elements.clear();
    dst->element_ids.clear();
    dst->element_queues.clear();
    return;
  }
  ReplaceQueueContents(dst, a, arena);
  for (size_t i = 0; i < a.elements.size(); ++i) {
    if (SameElementAt(a, b, i, arena)) continue;
    dst->elements[i] = NonexistentQueueElement(dst, arena);
    if (dst->elements_are_queues) {
      dst->element_queues[dst->ElementQueueKeyAt(i)] =
          DefaultElementQueue(*dst, arena);
    }
  }
}

bool SameAssocContents(const AssocArrayObject& a, const AssocArrayObject& b) {
  auto same = [](const auto& x, const auto& y) {
    if (x.size() != y.size()) return false;
    for (auto i = x.begin(), j = y.begin(); i != x.end(); ++i, ++j) {
      const bool kSameKey = !x.key_comp()(i->first, j->first) &&
                            !x.key_comp()(j->first, i->first);
      if (!kSameKey || !LogicallyEqual(i->second, j->second)) return false;
    }
    return true;
  };
  return same(a.int_data, b.int_data) && same(a.str_data, b.str_data);
}

bool MergeAssocOperands(AssocArrayObject* assoc, const Expr* rhs,
                        SimContext& ctx) {
  const AssocArrayObject* a = ctx.FindAssocArray(rhs->true_expr->text);
  const AssocArrayObject* b = ctx.FindAssocArray(rhs->false_expr->text);
  if (a == nullptr || b == nullptr) return false;
  const bool kSame = SameAssocContents(*a, *b);
  assoc->int_data = kSame ? a->int_data : decltype(assoc->int_data){};
  assoc->str_data = kSame ? a->str_data : decltype(assoc->str_data){};
  return true;
}

bool KnownPredicateHolds(const Logic4Vec& cond) {
  for (uint32_t w = 0; w < cond.nwords; ++w) {
    if (cond.words[w].aval != 0) return true;
  }
  return false;
}

void WriteMergedConditionalArray(std::string_view dst_name,
                                 const ArrayInfo& dst, const Expr* cond,
                                 SimContext& ctx, Arena& arena) {
  const Expr* t = cond->true_expr;
  const Expr* e = cond->false_expr;
  std::vector<Logic4Vec> tv;
  std::vector<Logic4Vec> ev;
  CollectFixedArrayElements(t->text, *ctx.FindArrayInfo(t->text), ctx, tv);
  CollectFixedArrayElements(e->text, *ctx.FindArrayInfo(e->text), ctx, ev);
  size_t count =
      std::min({static_cast<size_t>(dst.size), tv.size(), ev.size()});
  for (size_t i = 0; i < count; ++i) {
    auto offset = static_cast<uint32_t>(i);
    uint32_t idx =
        dst.is_descending ? dst.lo + dst.size - 1 - offset : dst.lo + offset;
    Variable* var = ctx.FindVariable(std::string(dst_name) + "[" +
                                     std::to_string(idx) + "]");
    if (var == nullptr) continue;
    StoreArrayElement(var, MergedConditionalElement(tv[i], ev[i], *var, arena),
                      arena);
  }
}

}  // namespace

void AssignConditionalToQueue(QueueObject* q, const Expr* cond, SimContext& ctx,
                              Arena& arena) {
  const bool kBinds = PatternBindsIdentifiers(cond->condition);
  if (kBinds) ctx.PushScope();
  const Truth kPredicate = EvalPredicateTruth(cond->condition, ctx, arena);
  const QueueObject* first =
      kPredicate == Truth::kFalse
          ? nullptr
          : QueueAssigned(*q, cond->true_expr, ctx, arena);
  if (kBinds) ctx.PopScope();
  if (kPredicate == Truth::kTrue) {
    ReplaceQueueContents(q, *first, arena);
    return;
  }
  const QueueObject* second = QueueAssigned(*q, cond->false_expr, ctx, arena);
  if (first == nullptr) {
    ReplaceQueueContents(q, *second, arena);
    return;
  }
  AssignMergedQueues(q, *first, *second, arena);
}

bool TryConditionalAssocAssign(const Stmt* stmt, SimContext& ctx,
                               Arena& arena) {
  const Expr* rhs = stmt->rhs;
  if (rhs == nullptr || rhs->kind != ExprKind::kTernary ||
      stmt->lhs->kind != ExprKind::kIdentifier ||
      rhs->true_expr->kind != ExprKind::kIdentifier ||
      rhs->false_expr->kind != ExprKind::kIdentifier)
    return false;
  const std::string_view kTarget = stmt->lhs->text;
  AssocArrayObject* assoc = ctx.FindAssocArray(kTarget);
  if (assoc == nullptr) return false;
  const Truth kPredicate = TruthOf(EvalExpr(rhs->condition, ctx, arena));
  if (kPredicate != Truth::kAmbiguous) {
    auto* chosen = arena.Create<Stmt>(*stmt);
    chosen->rhs = kPredicate == Truth::kTrue ? rhs->true_expr : rhs->false_expr;
    ExecBlockingAssignImpl(chosen, ctx, arena);
    return true;
  }
  const bool kMerged = MergeAssocOperands(assoc, rhs, ctx);
  if (kMerged) NotifyOwningVar(ctx, kTarget);
  return kMerged;
}

bool TryConditionalArrayAssign(const Stmt* stmt, SimContext& ctx,
                               Arena& arena) {
  const Expr* rhs = stmt->rhs;
  if (rhs == nullptr || rhs->kind != ExprKind::kTernary ||
      stmt->lhs->kind != ExprKind::kIdentifier)
    return false;
  const ArrayInfo* dst = ctx.FindArrayInfo(stmt->lhs->text);
  const Expr* t = rhs->true_expr;
  const Expr* e = rhs->false_expr;
  if (dst == nullptr || dst->is_dynamic || dst->is_queue ||
      !dst->dim_sizes.empty() || t->kind != ExprKind::kIdentifier ||
      e->kind != ExprKind::kIdentifier || !ctx.FindArrayInfo(t->text) ||
      !ctx.FindArrayInfo(e->text))
    return false;
  Logic4Vec cond = EvalExpr(rhs->condition, ctx, arena);
  if (!cond.IsKnown()) {
    WriteMergedConditionalArray(stmt->lhs->text, *dst, rhs, ctx, arena);
    return true;
  }
  const Expr* src = KnownPredicateHolds(cond) ? t : e;
  CopyArrayElements(stmt->lhs->text, *dst, src->text,
                    *ctx.FindArrayInfo(src->text), ctx);
  return true;
}

}  // namespace delta
