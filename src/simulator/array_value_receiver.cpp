#include "simulator/array_value_receiver.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iterator>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/typename_writer.h"
#include "elaborator/value_kind.h"
#include "parser/ast_expr.h"
#include "simulator/element_queue_rows.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_array_internal.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/evaluation.h"
#include "simulator/evaluation_internal.h"
#include "simulator/operand_type.h"
#include "simulator/pattern_match.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

namespace {

constexpr std::string_view kHeldName = "array receiver";

bool IsSlice(const Expr* value) {
  return value->kind == ExprKind::kSelect && value->index_end != nullptr;
}

bool IsUnnamedArray(const Expr* value, SimContext& ctx) {
  return (IsSlice(value) || value->kind == ExprKind::kTernary ||
          value->kind == ExprKind::kCast) &&
         ArrayOperandOf(value, ctx).dims > 0;
}

ElementKind StoredAs(ValueKind kind) {
  switch (kind) {
    case ValueKind::kIntegral:
      return ElementKind::kIntegral;
    case ValueKind::kReal:
      return ElementKind::kReal;
    case ValueKind::kString:
      return ElementKind::kString;
    default:
      return ElementKind::kOther;
  }
}

QueueObject EmptyQueueOf(const ArrayOperand& array) {
  const SelfType& type = array.element.type;
  QueueObject queue;
  queue.elem_width = type.width;
  queue.is_4state = type.four_state;
  queue.is_signed = type.is_signed;
  queue.element_kind = StoredAs(array.element.kind);
  if (array.dims == 1) return queue;
  std::vector<uint32_t> sizes = array.sizes;
  sizes.resize(array.dims);
  queue.elements_are_queues = true;
  queue.nested_queue_levels = static_cast<uint32_t>(array.dims - 2);
  queue.element_array_size = sizes[1];
  for (size_t d = 2; d < sizes.size(); ++d)
    queue.element_inner_dims.push_back(
        {.size = sizes[d], .lo = 0, .descending = false});
  return queue;
}

void HoldQueue(const QueueObject& queue, SimContext& ctx) {
  QueueObject* held =
      ctx.CreateQueue(kHeldName, queue.elem_width, -1, queue.is_4state);
  *held = queue;
}

void HoldRows(const ArrayOperand& array,
              const std::vector<FixedDimShape>& bounds,
              const std::vector<Logic4Vec>& leaves, SimContext& ctx,
              Arena& arena) {
  ArrayInfo info;
  info.lo = static_cast<uint32_t>(bounds.front().lo);
  info.size = bounds.front().size;
  info.is_descending = bounds.front().descending;
  info.elem_width = array.element.type.width;
  info.is_4state = array.element.type.four_state;
  info.elem_is_signed = array.element.type.is_signed;
  for (const FixedDimShape& dim : bounds) {
    info.dim_los.push_back(static_cast<uint32_t>(dim.lo));
    info.dim_sizes.push_back(dim.size);
    info.dim_descending.push_back(dim.descending);
  }
  ctx.RegisterArrayInScope(kHeldName, info);
  for (size_t k = 0; k < leaves.size(); ++k) {
    BindElementIterator(
        *arena.Create<std::string>(
            std::string(kHeldName) +
            ArrayElementSuffixAt(info, static_cast<uint32_t>(k))),
        leaves[k], ctx);
  }
}

void HoldLeaves(const ArrayOperand& array, std::vector<FixedDimShape> bounds,
                const std::vector<Logic4Vec>& leaves, SimContext& ctx,
                Arena& arena) {
  if (array.dims == 1) {
    QueueObject queue = EmptyQueueOf(array);
    queue.elements = leaves;
    queue.AssignFreshIds();
    HoldQueue(queue, ctx);
    return;
  }
  bounds.front().size =
      static_cast<uint32_t>(leaves.size() / LeavesOfElement(array));
  HoldRows(array, bounds, leaves, ctx, arena);
}

std::vector<Logic4Vec> LeavesOf(const Expr* array, SimContext& ctx,
                                Arena& arena) {
  std::vector<Logic4Vec> leaves;
  if (const QueueObject* queue = FindQueueOfBase(array, ctx, arena)) {
    CollectElementQueueLeaves(*queue, arena, leaves);
  } else {
    CollectArrayItemElements(array, ctx, arena, leaves);
  }
  return leaves;
}

struct SliceRun {
  int64_t first;
  int64_t count;
};

SliceRun RunOf(const Expr* slice, const FixedDimShape& dim, SimContext& ctx,
               Arena& arena) {
  const Logic4Vec kIndex = EvalExpr(slice->index, ctx, arena);
  const int64_t kFrom = SelectBoundValue(kIndex);
  const int64_t kTo = SelectBoundValue(EvalExpr(slice->index_end, ctx, arena));
  const bool kIndexed =
      slice->is_part_select_plus || slice->is_part_select_minus;
  const int64_t kCount = kIndexed ? kTo : std::abs(kFrom - kTo) + 1;
  if (HasUnknownBits(kIndex)) return {.first = dim.size, .count = kCount};
  int64_t low = kIndexed ? kFrom : std::min(kFrom, kTo);
  if (slice->is_part_select_minus) low -= kCount - 1;
  return {
      .first = dim.descending ? dim.lo + dim.size - low - kCount : low - dim.lo,
      .count = kCount};
}

std::vector<Logic4Vec> LeavesWithin(const SliceRun& run,
                                    const std::vector<Logic4Vec>& whole,
                                    const ArrayOperand& array, SimContext& ctx,
                                    Arena& arena) {
  const auto kEach = static_cast<int64_t>(LeavesOfElement(array));
  std::vector<Logic4Vec> leaves;
  leaves.reserve(static_cast<size_t>(run.count * kEach));
  for (int64_t at = run.first * kEach; at < (run.first + run.count) * kEach;
       ++at) {
    const bool kWithin = at >= 0 && at < std::ssize(whole);
    leaves.push_back(kWithin ? whole[static_cast<size_t>(at)]
                             : MissingElementOf(array, array.element.type.width,
                                                ctx, arena));
  }
  return leaves;
}

QueueObject SliceOf(QueueObject& source, const Expr* slice, SimContext& ctx,
                    Arena& arena) {
  const std::vector<size_t> kPositions =
      QueueSlicePositions(slice, &source, ctx, arena);
  QueueObject taken = source;
  taken.index_lo = 0;
  taken.index_descending = false;
  taken.elements.clear();
  taken.element_queues.clear();
  taken.elements.reserve(kPositions.size());
  for (size_t pos : kPositions) taken.elements.push_back(source.elements[pos]);
  taken.AssignFreshIds();
  for (size_t i = 0; source.elements_are_queues && i < kPositions.size(); ++i) {
    taken.element_queues[taken.element_ids[i]] = CopyOfQueue(
        *ElementQueueOrDefault(source, kPositions[i], arena), arena);
  }
  return taken;
}

void HoldSlice(const Expr* slice, const ArrayOperand& array, SimContext& ctx,
               Arena& arena) {
  std::vector<FixedDimShape> bounds = FixedBoundsOf(slice, ctx);
  const bool kFixed = bounds.size() == array.dims;
  QueueObject* source =
      kFixed ? nullptr : FindQueueOfBase(slice->base, ctx, arena);
  if (source != nullptr) {
    HoldQueue(SliceOf(*source, slice, ctx, arena), ctx);
    return;
  }
  if (!kFixed && array.dims > 1) {
    HoldQueue(*QueueAssigned(EmptyQueueOf(array), slice, ctx, arena), ctx);
    return;
  }
  const std::vector<Logic4Vec> kWhole = LeavesOf(slice->base, ctx, arena);
  if (!kFixed) {
    bounds.assign(1, FixedDimShape{.size = static_cast<uint32_t>(kWhole.size()),
                                   .lo = 0,
                                   .descending = false});
  }
  const std::vector<Logic4Vec> kLeaves = LeavesWithin(
      RunOf(slice, bounds.front(), ctx, arena), kWhole, array, ctx, arena);
  bounds.front() = {.size = 0, .lo = 0, .descending = false};
  HoldLeaves(array, bounds, kLeaves, ctx, arena);
}

void HoldConditional(const Expr* value, const ArrayOperand& array,
                     SimContext& ctx, Arena& arena) {
  const Expr* first = value;
  while (first->kind == ExprKind::kTernary) first = first->true_expr;
  const std::vector<FixedDimShape> kBounds = FixedBoundsOf(first, ctx);
  if (array.dims == 1 || kBounds.size() != array.dims) {
    HoldQueue(*QueueAssigned(EmptyQueueOf(array), value, ctx, arena), ctx);
    return;
  }
  std::vector<Logic4Vec> leaves;
  CollectArrayItemElements(value, ctx, arena, leaves);
  HoldLeaves(array, kBounds, leaves, ctx, arena);
}

void HoldAssoc(const Expr* value, SimContext& ctx, Arena& arena) {
  const AssocArrayObject* taken = AssocValueOf(value, ctx, arena);
  AssocArrayObject* held =
      ctx.CreateAssocArray(kHeldName, taken->elem_width, taken->is_string_key);
  *held = *taken;
}

const Expr* WithUnknownCondition(const Expr& conditional, Arena& arena) {
  auto* unknown = arena.Create<Expr>();
  unknown->kind = ExprKind::kUnbasedUnsizedLiteral;
  unknown->range = conditional.condition->range;
  unknown->text = "'x";
  auto* merged = arena.Create<Expr>(conditional);
  merged->condition = unknown;
  return merged;
}

}  // namespace

ArrayValueReceiver::ArrayValueReceiver(const Expr* call, SimContext& ctx,
                                       Arena& arena)
    : ctx_(ctx), arena_(arena), call_(call) {
  const Expr* access = call->kind == ExprKind::kCall ? call->lhs : call;
  if (!SelectsNamedMember(access) || !IsUnnamedArray(access->lhs, ctx)) return;
  ctx.PushScope();
  scoped_ = true;
  call_ = CallOnReceiver(call, Settled(access->lhs), arena);
  settled_call_.emplace(call_, ctx, arena);
}

ArrayValueReceiver::~ArrayValueReceiver() {
  if (!scoped_) return;
  settled_call_.reset();
  ctx_.PopScope();
}

const Expr* ArrayValueReceiver::Settled(const Expr* value) {
  if (value->kind == ExprKind::kTernary &&
      !PatternBindsIdentifiers(value->condition)) {
    const Truth kTruth = EvalPredicateTruth(value->condition, ctx_, arena_);
    if (kTruth != Truth::kAmbiguous) {
      return Settled(kTruth == Truth::kTrue ? value->true_expr
                                            : value->false_expr);
    }
    return Held(WithUnknownCondition(*value, arena_));
  }
  if (value->kind == ExprKind::kCast)
    return DeclareCastValue(value, ctx_, arena_);
  return IsUnnamedArray(value, ctx_) ? Held(value) : value;
}

const Expr* ArrayValueReceiver::Held(const Expr* value) {
  const CallResultReceiverScope kCalled(value, ctx_, arena_);
  const ArrayOperand kArray = ArrayOperandOf(value, ctx_);
  if (kArray.is_assoc) {
    HoldAssoc(value, ctx_, arena_);
  } else if (IsSlice(value)) {
    HoldSlice(value, kArray, ctx_, arena_);
  } else {
    HoldConditional(value, kArray, ctx_, arena_);
  }
  ctx_.RecordLocalLayout(kHeldName, kArray.layout);
  auto* name = arena_.Create<Expr>();
  name->kind = ExprKind::kIdentifier;
  name->range = value->range;
  name->text = kHeldName;
  return name;
}

}  // namespace delta
