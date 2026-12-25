#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <ranges>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "elaborator/value_kind.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/evaluation_internal.h"
#include "simulator/operand_type.h"
#include "simulator/pattern_match.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/stream_members.h"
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

bool SameAssocElements(const AssocArrayObject& a, const AssocArrayObject& b,
                       Arena& arena) {
  if (a.elements_are_queues) {
    return std::ranges::equal(
        RowsOfAssoc(a), RowsOfAssoc(b),
        [&arena](const QueueObject* x, const QueueObject* y) {
          return SameElements(*x, *y, arena);
        });
  }
  std::vector<Logic4Vec> first;
  std::vector<Logic4Vec> second;
  CollectAssocValues(a, arena, first);
  CollectAssocValues(b, arena, second);
  return std::ranges::equal(first, second, LogicallyEqual);
}

bool SameAssocContents(const AssocArrayObject& a, const AssocArrayObject& b,
                       Arena& arena) {
  auto same_keys = [](const auto& x, const auto& y) {
    return std::ranges::equal(x | std::views::keys, y | std::views::keys);
  };
  return same_keys(a.int_data, b.int_data) &&
         same_keys(a.str_data, b.str_data) && SameAssocElements(a, b, arena);
}

bool MergeAssocOperands(AssocArrayObject* assoc, const Expr* rhs,
                        SimContext& ctx) {
  const AssocArrayObject* a = ctx.FindAssocArray(rhs->true_expr->text);
  const AssocArrayObject* b = ctx.FindAssocArray(rhs->false_expr->text);
  if (a == nullptr || b == nullptr) return false;
  const bool kSame = SameAssocContents(*a, *b, ctx.GetArena());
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

template <typename Taken>
struct ConditionalOperands {
  Truth predicate = Truth::kAmbiguous;
  Taken first = {};
  Taken second = {};

  const Taken& Chosen() const {
    return predicate == Truth::kTrue ? first : second;
  }
};

template <typename Taken, typename Take>
ConditionalOperands<Taken> TakeOperands(const Expr* cond, SimContext& ctx,
                                        Arena& arena, const Take& take) {
  ConditionalOperands<Taken> operands;
  const bool kBinds = PatternBindsIdentifiers(cond->condition);
  if (kBinds) ctx.PushScope();
  operands.predicate = EvalPredicateTruth(cond->condition, ctx, arena);
  if (operands.predicate != Truth::kFalse)
    operands.first = take(cond->true_expr);
  if (kBinds) ctx.PopScope();
  if (operands.predicate != Truth::kTrue)
    operands.second = take(cond->false_expr);
  return operands;
}

}  // namespace

Logic4Vec MissingElementOf(const ArrayOperand& array, uint32_t width,
                           SimContext& ctx, Arena& arena) {
  constexpr uint32_t kRealBits = 64;
  if (array.element.kind == ValueKind::kReal)
    return MakeRealVec(arena, 0.0, kRealBits);
  if (array.element.kind == ValueKind::kString) {
    Logic4Vec empty = StringToLogic4Vec(arena, "");
    empty.is_string = true;
    return empty;
  }
  if (array.layout != nullptr && !array.layout->is_packed)
    return NonexistentAggregateElement(*array.layout, ctx, arena);
  return array.element.type.four_state ? MakeAllX(arena, width)
                                       : MakeLogic4VecVal(arena, width, 0);
}

namespace {

using ArrayLeaves = std::vector<Logic4Vec>;

void MergeArrays(const Expr* cond,
                 const ConditionalOperands<ArrayLeaves>& taken, SimContext& ctx,
                 Arena& arena, ArrayLeaves& out) {
  const ArrayLeaves& first = taken.first;
  const ArrayLeaves& second = taken.second;
  if (first.size() != second.size()) return;
  const ArrayOperand kArray = ArrayOperandOf(cond, ctx);
  const size_t kLeaves = LeavesOfElement(kArray);
  for (size_t at = 0; at < first.size(); at += kLeaves) {
    const size_t kEnd = std::min(at + kLeaves, first.size());
    bool same = true;
    for (size_t i = at; i < kEnd; ++i)
      same = same && LogicallyEqual(first[i], second[i]);
    for (size_t i = at; i < kEnd; ++i) {
      out.push_back(same
                        ? first[i]
                        : MissingElementOf(kArray, first[i].width, ctx, arena));
    }
  }
}

}  // namespace

bool CollectConditionalArray(const Expr* item, SimContext& ctx, Arena& arena,
                             std::vector<Logic4Vec>& out) {
  if (item->kind != ExprKind::kTernary || ArrayOperandOf(item, ctx).dims == 0)
    return false;
  const auto kTaken =
      TakeOperands<ArrayLeaves>(item, ctx, arena, [&](const Expr* operand) {
        ArrayLeaves leaves;
        CollectArrayOperand(operand, ctx, arena, leaves);
        return leaves;
      });
  if (kTaken.predicate == Truth::kAmbiguous) {
    MergeArrays(item, kTaken, ctx, arena, out);
    return true;
  }
  out.insert(out.end(), kTaken.Chosen().begin(), kTaken.Chosen().end());
  return true;
}

static const AssocArrayObject* AssocOperand(const Expr* operand,
                                            SimContext& ctx, Arena& arena) {
  if (ArrayOperandOf(operand, ctx).is_assoc)
    return AssocValueOf(operand, ctx, arena);
  ctx.GetDiag().Error(operand->range.start,
                      "the operands of a conditional operator shall be of "
                      "equivalent types",
                      Subclause("11.4.11"));
  return arena.Create<AssocArrayObject>();
}

static const AssocArrayObject* ConditionalAssoc(const Expr* cond,
                                                SimContext& ctx, Arena& arena) {
  const auto kTaken = TakeOperands<const AssocArrayObject*>(
      cond, ctx, arena,
      [&](const Expr* operand) { return AssocOperand(operand, ctx, arena); });
  if (kTaken.predicate != Truth::kAmbiguous) return kTaken.Chosen();
  return SameAssocContents(*kTaken.first, *kTaken.second, arena)
             ? kTaken.first
             : arena.Create<AssocArrayObject>();
}

static const AssocArrayObject* AssocOfCast(const Expr* cast, SimContext& ctx,
                                           Arena& arena) {
  ctx.PushScope();
  const AssocArrayObject* held =
      ctx.FindAssocArray(DeclareCastValue(cast, ctx, arena)->text);
  ctx.PopScope();
  return held;
}

const AssocArrayObject* AssocValueOf(const Expr* value, SimContext& ctx,
                                     Arena& arena) {
  if (value->kind == ExprKind::kTernary)
    return ConditionalAssoc(value, ctx, arena);
  if (value->kind == ExprKind::kCast) return AssocOfCast(value, ctx, arena);
  auto* mapped = arena.Create<AssocArrayObject>();
  if (TryCollectAssocMapResult(value, ctx, arena, *mapped)) return mapped;
  if (const AssocArrayObject* found = FindAssocArrayOfBase(value, ctx, arena))
    return found;
  while (value->kind == ExprKind::kSelect) value = value->base;
  if (value->kind == ExprKind::kMemberAccess) ReportNullHandleRead(value, ctx);
  return mapped;
}

bool CollectAssocArray(const Expr* item, SimContext& ctx, Arena& arena,
                       std::vector<Logic4Vec>& out) {
  if (!ArrayOperandOf(item, ctx).is_assoc) return false;
  const AssocArrayObject& taken = *AssocValueOf(item, ctx, arena);
  std::vector<Logic4Vec> values;
  CollectAssocValues(taken, arena, values);
  for (Logic4Vec& value : values) TakeElementType(taken, value);
  out.insert(out.end(), values.begin(), values.end());
  return true;
}

void AssignConditionalToQueue(QueueObject* q, const Expr* cond, SimContext& ctx,
                              Arena& arena) {
  const auto kTaken = TakeOperands<const QueueObject*>(
      cond, ctx, arena, [&](const Expr* operand) {
        return QueueAssigned(*q, operand, ctx, arena);
      });
  if (kTaken.predicate == Truth::kAmbiguous) {
    AssignMergedQueues(q, *kTaken.first, *kTaken.second, arena);
    return;
  }
  ReplaceQueueContents(q, *kTaken.Chosen(), arena);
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
