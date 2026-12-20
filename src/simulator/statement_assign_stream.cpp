#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_string.h"
#include "simulator/evaluation.h"
#include "simulator/queue_bound.h"
#include "simulator/select_width.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/statement_assign_stream_property.h"
#include "simulator/variable.h"

namespace delta {

struct StreamElemInfo {
  const Expr* expr = nullptr;
  uint32_t width = 0;
  std::string target_name = {};
  QueueObject* queue = nullptr;
  size_t index = 0;
};

struct StreamEnv {
  SimContext& ctx;
  Arena& arena;
};

struct StreamView {
  const Logic4Vec& stream;
  uint32_t total_width;
};

struct GreedyRoom {
  uint32_t bits = 0;
  bool taken = false;
};

static int64_t RangeBound(const Logic4Vec& val) {
  constexpr int64_t kFar = 0x100'0000'0000;
  return std::clamp(SelectBoundValue(val), -kFar, kFar);
}

StreamSliceRange ResolveWithRange(const Expr* with_expr, SimContext& ctx,
                                  Arena& arena, const ArrayGeom& geom) {
  const Logic4Vec kFirst = EvalExpr(with_expr->index, ctx, arena);
  const Logic4Vec kSecond = with_expr->index_end != nullptr
                                ? EvalExpr(with_expr->index_end, ctx, arena)
                                : kFirst;
  if (HasUnknownBits(kFirst) || HasUnknownBits(kSecond))
    return {.start = -1, .count = geom.varies ? 0U : 1U};
  const int64_t kLeft = RangeBound(kFirst);
  const int64_t kRight = RangeBound(kSecond);
  int64_t start = std::min(kLeft, kRight);
  int64_t count = std::max(kLeft, kRight) - start + 1;
  if (with_expr->is_part_select_plus) {
    start = kLeft;
    count = kRight;
  } else if (with_expr->is_part_select_minus) {
    start = kLeft - kRight + 1;
    count = kRight;
  } else if (geom.varies && kLeft > kRight) {
    count = 0;
  }
  constexpr int64_t kMost = std::numeric_limits<uint32_t>::max();
  return {.start = start - geom.lo,
          .count = static_cast<uint32_t>(std::clamp<int64_t>(count, 0, kMost))};
}

ArrayGeom GeomOfArray(const ArrayInfo& info) {
  return {
      .size = info.size, .lo = static_cast<int32_t>(info.lo), .varies = false};
}

ArrayGeom GeomOfQueue(const QueueObject& queue) {
  return {.size = static_cast<uint32_t>(queue.elements.size()),
          .lo = 0,
          .varies = true};
}

static bool KeepItemsWithin(StreamSliceRange& range, int64_t size) {
  if (range.count == 0) return true;
  const int64_t kEnd = range.start + range.count;
  const int64_t kFirst = std::max<int64_t>(range.start, 0);
  const int64_t kLast = std::min(kEnd, size);
  const bool kInside = kFirst == range.start && kLast == kEnd;
  range.start = kFirst;
  range.count = kLast > kFirst ? static_cast<uint32_t>(kLast - kFirst) : 0;
  return kInside;
}

static StreamSliceRange ArrayItems(const Expr* elem, const ArrayInfo& info,
                                   StreamEnv env, bool& inside) {
  StreamSliceRange range = ResolveWithRange(elem->stream_range, env.ctx,
                                            env.arena, GeomOfArray(info));
  inside = KeepItemsWithin(range, info.size);
  return range;
}

static StreamSliceRange QueueItems(const Expr* elem, const QueueObject& queue,
                                   StreamEnv env, bool& inside) {
  StreamSliceRange range = ResolveWithRange(elem->stream_range, env.ctx,
                                            env.arena, GeomOfQueue(queue));
  inside = KeepItemsWithin(range, std::numeric_limits<int64_t>::max());
  return range;
}

static const ArrayInfo* FixedArrayNamed(const Expr* elem, SimContext& ctx) {
  if (elem->kind != ExprKind::kIdentifier) return nullptr;
  const ArrayInfo* info = ctx.FindArrayInfo(elem->text);
  return info == nullptr || info->is_dynamic ? nullptr : info;
}

static QueueObject* QueueNamed(const Expr* elem, SimContext& ctx) {
  if (elem->kind != ExprKind::kIdentifier ||
      FixedArrayNamed(elem, ctx) != nullptr) {
    return nullptr;
  }
  return ctx.FindQueue(elem->text);
}

static bool IsGreedyTarget(const Expr* elem, SimContext& ctx) {
  return elem->stream_range == nullptr && QueueNamed(elem, ctx) != nullptr;
}

static bool IsStreamSelectElement(const Expr* elem) {
  return elem->kind == ExprKind::kSelect && elem->base != nullptr;
}

static uint32_t StreamElementClaimedBits(const Expr* elem, const Variable& var,
                                         StreamEnv env) {
  if (IsStreamSelectElement(elem))
    return SelectExprWidth(var, elem, env.ctx, env.arena);
  return var.value.width;
}

static uint32_t FixedTargetBits(const Expr* elem, StreamEnv env) {
  bool inside = true;
  if (const ArrayInfo* info = FixedArrayNamed(elem, env.ctx)) {
    const uint32_t kCount = elem->stream_range != nullptr
                                ? ArrayItems(elem, *info, env, inside).count
                                : ArrayElementCount(*info);
    return kCount * info->elem_width;
  }
  if (const QueueObject* queue = QueueNamed(elem, env.ctx)) {
    return elem->stream_range != nullptr
               ? QueueItems(elem, *queue, env, inside).count * queue->elem_width
               : 0;
  }
  const Variable* var = ResolveLhsVariable(elem, env.ctx);
  return var != nullptr ? StreamElementClaimedBits(elem, *var, env) : 0;
}

static uint32_t FixedTargetBitsFrom(const UnpackPlan& plan, size_t first,
                                    StreamEnv env) {
  uint32_t bits = 0;
  for (size_t i = first; i < plan.steps.size(); ++i)
    bits += FixedTargetBits(plan.steps[i].target, env);
  return bits;
}

static void ReportRangeOutsideArray(const Expr* elem, SimContext& ctx) {
  ctx.GetDiag().Error(elem->range.start,
                      "streaming unpack with-range exceeds fixed array bounds",
                      Subclause("11.4.14.4"));
}

static void CollectArrayTarget(const Expr* elem, const ArrayInfo& info,
                               StreamEnv env,
                               std::vector<StreamElemInfo>& elems) {
  const std::string kName(elem->text);
  if (elem->stream_range == nullptr) {
    const uint32_t kCount = ArrayElementCount(info);
    for (uint32_t k = 0; k < kCount; ++k) {
      elems.push_back({.expr = elem,
                       .width = info.elem_width,
                       .target_name = kName + ArrayElementSuffixAt(info, k),
                       .queue = nullptr,
                       .index = 0});
    }
    return;
  }
  bool inside = true;
  const StreamSliceRange kItems = ArrayItems(elem, info, env, inside);
  if (!inside) ReportRangeOutsideArray(elem, env.ctx);
  for (uint32_t i = 0; i < kItems.count; ++i) {
    const auto kOffset =
        static_cast<uint32_t>(kItems.ItemFromLeft(i, info.is_descending));
    elems.push_back(
        {.expr = elem,
         .width = info.elem_width,
         .target_name = kName + "[" + std::to_string(info.lo + kOffset) + "]",
         .queue = nullptr,
         .index = 0});
  }
}

static void CollectQueueItems(const Expr* elem, QueueObject& queue,
                              uint32_t width, const StreamSliceRange& items,
                              std::vector<StreamElemInfo>& elems) {
  for (uint32_t i = 0; i < items.count; ++i) {
    elems.push_back({.expr = elem,
                     .width = width,
                     .target_name = {},
                     .queue = &queue,
                     .index = static_cast<size_t>(items.start) + i});
  }
}

void ReportNegativeWithRange(const Expr* elem, SimContext& ctx) {
  ctx.GetDiag().Error(
      elem->range.start,
      "a with range on a dynamic array or queue shall be non-negative",
      Subclause("11.4.14.4"));
}

static void CollectQueueWithRange(const Expr* elem, QueueObject& queue,
                                  StreamEnv env,
                                  std::vector<StreamElemInfo>& elems) {
  bool inside = true;
  const StreamSliceRange kItems = QueueItems(elem, queue, env, inside);
  if (!inside) ReportNegativeWithRange(elem, env.ctx);
  const size_t kNeeded =
      kItems.count == 0 ? 0 : static_cast<size_t>(kItems.start) + kItems.count;
  while (queue.elements.size() < kNeeded)
    queue.elements.push_back(MakeLogic4Vec(env.arena, queue.elem_width));
  queue.AllocateIdsForAppended();
  CollectQueueItems(elem, queue, queue.elem_width, kItems, elems);
}

static uint32_t GreedyElementWidth(const QueueObject& queue, uint32_t bits) {
  return queue.elem_width != 0 ? queue.elem_width : bits / 8 * 8;
}

static void CollectGreedyQueue(const Expr* elem, QueueObject& queue,
                               GreedyRoom& room, Arena& arena,
                               std::vector<StreamElemInfo>& elems) {
  const uint32_t kWidth = GreedyElementWidth(queue, room.bits);
  const uint32_t kCount = room.taken || kWidth == 0 ? 0 : room.bits / kWidth;
  room.taken = true;
  queue.elements.clear();
  for (uint32_t i = 0; i < kCount; ++i)
    queue.elements.push_back(MakeLogic4Vec(arena, kWidth));
  queue.AssignFreshIds();
  CollectQueueItems(elem, queue, kWidth, {.start = 0, .count = kCount}, elems);
}

static void CollectTarget(const Expr* elem, StreamEnv env, GreedyRoom& room,
                          std::vector<StreamElemInfo>& elems) {
  if (const ArrayInfo* info = FixedArrayNamed(elem, env.ctx)) {
    CollectArrayTarget(elem, *info, env, elems);
  } else if (QueueObject* queue = QueueNamed(elem, env.ctx)) {
    if (elem->stream_range != nullptr) {
      CollectQueueWithRange(elem, *queue, env, elems);
    } else {
      CollectGreedyQueue(elem, *queue, room, env.arena, elems);
    }
  } else if (const Variable* var = ResolveLhsVariable(elem, env.ctx)) {
    elems.push_back({.expr = elem,
                     .width = StreamElementClaimedBits(elem, *var, env),
                     .target_name = {},
                     .queue = nullptr,
                     .index = 0});
  }
}

static void CopyOneStreamBit(const Logic4Vec& src, Logic4Vec& dst,
                             uint32_t sbit, uint32_t dbit) {
  uint32_t sw = sbit / 64, sb = sbit % 64;
  uint32_t dw = dbit / 64, db = dbit % 64;
  if (sw >= src.nwords) return;
  if ((src.words[sw].aval >> sb) & 1U) dst.words[dw].aval |= uint64_t{1} << db;
  if ((src.words[sw].bval >> sb) & 1U) dst.words[dw].bval |= uint64_t{1} << db;
}

static void CopyStreamSliceBits(const StreamView& src, Logic4Vec& dst,
                                uint32_t src_start, uint32_t dst_start,
                                uint32_t bits_to_copy) {
  for (uint32_t b = 0; b < bits_to_copy; ++b) {
    uint32_t dbit = dst_start + b;
    if (dbit >= src.total_width) break;
    CopyOneStreamBit(src.stream, dst, src_start + b, dbit);
  }
}

static Logic4Vec ReverseStreamSlices(const Logic4Vec& stream,
                                     uint32_t total_width, uint32_t ss,
                                     Arena& arena) {
  uint32_t nslices = (total_width + ss - 1) / ss;
  auto reordered = MakeLogic4Vec(arena, total_width);
  for (uint32_t i = 0; i < nslices; ++i) {
    uint32_t src_start = i * ss;
    uint32_t dst_start =
        total_width > (i + 1) * ss ? total_width - (i + 1) * ss : 0;
    uint32_t bits_to_copy = ss;
    if (src_start + bits_to_copy > total_width)
      bits_to_copy = total_width - src_start;
    CopyStreamSliceBits(StreamView{stream, total_width}, reordered, src_start,
                        dst_start, bits_to_copy);
  }
  return reordered;
}

static Logic4Vec ExtractStreamBits(const Logic4Vec& stream, uint32_t bit_offset,
                                   uint32_t width, uint32_t total_width,
                                   Arena& arena) {
  auto result = MakeLogic4Vec(arena, width);
  for (uint32_t b = 0; b < width; ++b) {
    uint32_t sbit = bit_offset + b;
    if (sbit >= total_width) break;
    CopyOneStreamBit(stream, result, sbit, b);
  }
  return result;
}

static Logic4Vec BuildLeftAlignedStream(const Logic4Vec& rhs_val,
                                        uint32_t total_width, Arena& arena) {
  if (rhs_val.width <= total_width) return rhs_val;
  uint32_t shift = rhs_val.width - total_width;
  Logic4Vec stream = MakeLogic4Vec(arena, total_width);
  for (uint32_t b = 0; b < total_width; ++b) {
    CopyOneStreamBit(rhs_val, stream, shift + b, b);
  }
  return stream;
}

static Logic4Vec StreamInTargetOrder(const Expr* lhs, const Logic4Vec& stream,
                                     StreamEnv env) {
  if (lhs->op != TokenKind::kLtLt) return stream;
  const uint32_t kSliceSize = StreamSliceSize(lhs->lhs, env.ctx, env.arena);
  return ReverseStreamSlices(stream, stream.width, kSliceSize, env.arena);
}

static Logic4Vec AsQueueElement(const QueueObject& queue, Logic4Vec value,
                                Arena& arena) {
  if (!queue.is_4state) CoerceTo2State(value);
  if (queue.elem_width != 0) return value;
  Logic4Vec text = StripStringZeros(value, arena);
  text.is_string = true;
  return text;
}

static void StoreStreamValueToVar(Variable* var, const Logic4Vec& value) {
  if (var->is_forced) return;
  var->value = value;
  if (!var->is_4state) CoerceTo2State(var->value);
  var->NotifyWatchers();
}

static void WriteStreamNamedVar(const StreamElemInfo& ei, const Logic4Vec& bits,
                                StreamEnv env) {
  auto* var = env.ctx.FindVariable(ei.target_name);
  if (!var) {
    var = env.ctx.CreateVariable(*env.arena.Create<std::string>(ei.target_name),
                                 ei.width);
  }
  StoreStreamValueToVar(var, bits);
}

static void WriteStreamElement(const StreamElemInfo& ei, const Logic4Vec& bits,
                               StreamEnv env) {
  if (ei.queue != nullptr) {
    if (ei.index < ei.queue->elements.size()) {
      ei.queue->elements[ei.index] = AsQueueElement(*ei.queue, bits, env.arena);
    }
    return;
  }
  if (!ei.target_name.empty()) {
    WriteStreamNamedVar(ei, bits, env);
    return;
  }
  auto* var = ResolveLhsVariable(ei.expr, env.ctx);
  if (!var) return;
  if (IsStreamSelectElement(ei.expr)) {
    WriteBitSelect(var, ei.expr, bits, env.ctx, env.arena);
    return;
  }
  StoreStreamValueToVar(var, bits);
}

static void FinishStep(const UnpackStep& step, SimContext& ctx) {
  if (QueueObject* queue = QueueNamed(step.target, ctx)) {
    EnforceQueueBound(queue, "streaming assignment", step.target->range.start,
                      ctx);
    ++queue->generation;
    if (!step.write_back) AnnounceQueueChange(step.target, nullptr, ctx);
  }
  if (step.write_back) step.write_back();
}

static void ReportShortStream(const Expr* lhs, SimContext& ctx) {
  ctx.GetDiag().Error(lhs->range.start,
                      "too few bits in stream for streaming unpack",
                      Subclause("11.4.14.3"));
}

static void ReportPassedOver(const Expr* lhs, const UnpackPlan& plan,
                             SimContext& ctx) {
  if (plan.holds_cycle) {
    ctx.GetDiag().Error(lhs->range.start,
                        "the object unpacked into holds a handle to itself",
                        Subclause("11.4.14.1"));
  }
  if (plan.skips_a_value) {
    ctx.GetDiag().Error(lhs->range.start,
                        "a target of no bit-stream type is not unpacked into",
                        Subclause("11.4.14.1"));
  }
  if (plan.leaves_an_array) ReportRangeOutsideArray(lhs, ctx);
  if (plan.names_an_assoc) ReportAssocTakesStream(lhs->range.start, ctx);
}

static GreedyRoom RoomAtOnce(const UnpackPlan& plan, uint32_t stream_width,
                             StreamEnv env) {
  const bool kGreedy = std::any_of(
      plan.steps.begin(), plan.steps.end(), [&env](const UnpackStep& step) {
        return IsGreedyTarget(step.target, env.ctx);
      });
  const uint32_t kFixed = kGreedy ? FixedTargetBitsFrom(plan, 0, env) : 0;
  return {.bits = stream_width > kFixed ? stream_width - kFixed : 0,
          .taken = false};
}

static void StoreElementsAtOnce(const Expr* lhs, const Logic4Vec& stream,
                                const std::vector<StreamElemInfo>& elems,
                                StreamEnv env) {
  const Logic4Vec kOrdered = StreamInTargetOrder(lhs, stream, env);
  uint32_t bit_offset = kOrdered.width;
  for (const StreamElemInfo& ei : elems) {
    bit_offset -= ei.width;
    WriteStreamElement(ei,
                       ExtractStreamBits(kOrdered, bit_offset, ei.width,
                                         kOrdered.width, env.arena),
                       env);
  }
}

static void UnpackAtOnce(const Expr* lhs, const Logic4Vec& rhs_val,
                         const UnpackPlan& plan, StreamEnv env) {
  ReportPassedOver(lhs, plan, env.ctx);
  GreedyRoom room = RoomAtOnce(plan, rhs_val.width, env);
  std::vector<StreamElemInfo> elems;
  for (const UnpackStep& step : plan.steps)
    CollectTarget(step.target, env, room, elems);
  uint32_t total_width = 0;
  for (const StreamElemInfo& ei : elems) total_width += ei.width;
  if (rhs_val.width < total_width) {
    ReportShortStream(lhs, env.ctx);
    return;
  }
  if (total_width > 0) {
    StoreElementsAtOnce(lhs,
                        BuildLeftAlignedStream(rhs_val, total_width, env.arena),
                        elems, env);
  }
  for (const UnpackStep& step : plan.steps) FinishStep(step, env.ctx);
}

struct StreamCursor {
  Logic4Vec stream;
  uint32_t taken = 0;
  GreedyRoom room = {};
};

static Logic4Vec TakeStreamBits(StreamCursor& cursor, uint32_t width,
                                Arena& arena) {
  const uint32_t kTotal = cursor.stream.width;
  cursor.taken += width;
  if (cursor.taken > kTotal) return MakeLogic4Vec(arena, width);
  return ExtractStreamBits(cursor.stream, kTotal - cursor.taken, width, kTotal,
                           arena);
}

static uint32_t FixedBitsOfLaterTargets(const Expr* lhs, size_t current,
                                        StreamEnv env) {
  env.ctx.PushScope();
  UnpackPlan later;
  for (size_t i = current + 1; i < lhs->elements.size(); ++i)
    PlanUnpackInto(lhs->elements[i], env.ctx, env.arena, later);
  const uint32_t kBits = FixedTargetBitsFrom(later, 0, env);
  env.ctx.PopScope();
  return kBits;
}

static void UnpackOneInTurn(const Expr* lhs, size_t current,
                            StreamCursor& cursor, StreamEnv env) {
  UnpackPlan plan;
  PlanUnpackInto(lhs->elements[current], env.ctx, env.arena, plan);
  ReportPassedOver(lhs, plan, env.ctx);
  for (size_t i = 0; i < plan.steps.size(); ++i) {
    const UnpackStep& step = plan.steps[i];
    if (!cursor.room.taken && IsGreedyTarget(step.target, env.ctx)) {
      const uint32_t kClaimed = cursor.taken +
                                FixedTargetBitsFrom(plan, i + 1, env) +
                                FixedBitsOfLaterTargets(lhs, current, env);
      cursor.room.bits =
          cursor.stream.width > kClaimed ? cursor.stream.width - kClaimed : 0;
    }
    std::vector<StreamElemInfo> elems;
    CollectTarget(step.target, env, cursor.room, elems);
    for (const StreamElemInfo& ei : elems)
      WriteStreamElement(ei, TakeStreamBits(cursor, ei.width, env.arena), env);
    FinishStep(step, env.ctx);
  }
}

static void UnpackInTurn(const Expr* lhs, const Logic4Vec& rhs_val,
                         StreamRangePins& pins, StreamEnv env) {
  StreamCursor cursor{
      .stream = StreamInTargetOrder(lhs, rhs_val, env), .taken = 0, .room = {}};
  for (size_t i = 0; i < lhs->elements.size(); ++i) {
    pins.Pin(lhs->elements[i]);
    env.ctx.PushScope();
    UnpackOneInTurn(lhs, i, cursor, env);
    env.ctx.PopScope();
  }
  if (cursor.taken > cursor.stream.width) ReportShortStream(lhs, env.ctx);
}

static bool MayReadTarget(const Expr* e,
                          const std::vector<std::string_view>& written) {
  if (e == nullptr || written.empty()) return false;
  if (e->kind == ExprKind::kCall) return true;
  if (e->kind == ExprKind::kIdentifier &&
      std::find(written.begin(), written.end(), e->text) != written.end()) {
    return true;
  }
  auto reads = [&written](const Expr* child) {
    return MayReadTarget(child, written);
  };
  return reads(e->lhs) || reads(e->rhs) || reads(e->base) || reads(e->index) ||
         reads(e->index_end) || reads(e->condition) || reads(e->true_expr) ||
         reads(e->false_expr) ||
         std::any_of(e->args.begin(), e->args.end(), reads) ||
         std::any_of(e->elements.begin(), e->elements.end(), reads);
}

static bool PlanWholeUnpack(const Expr* lhs, StreamEnv env,
                            StreamRangePins& pins, UnpackPlan& plan) {
  for (const Expr* target : lhs->elements) {
    if (MayReadTarget(target->stream_range, plan.written)) return false;
    pins.Pin(target);
    PlanUnpackInto(target, env.ctx, env.arena, plan);
  }
  return true;
}

void UnpackStreamingConcatLhs(const Expr* lhs, const Logic4Vec& rhs_val,
                              SimContext& ctx, Arena& arena) {
  const StreamEnv kEnv{.ctx = ctx, .arena = arena};
  StreamRangePins pins(ctx, arena);
  ctx.PushScope();
  UnpackPlan plan;
  const bool kAtOnce = PlanWholeUnpack(lhs, kEnv, pins, plan);
  if (kAtOnce) UnpackAtOnce(lhs, rhs_val, plan, kEnv);
  ctx.PopScope();
  if (!kAtOnce) UnpackInTurn(lhs, rhs_val, pins, kEnv);
}

static Logic4Vec ExtractWidenedSlice(const Logic4Vec& src, uint32_t start,
                                     uint32_t width, Arena& arena) {
  auto out = MakeLogic4Vec(arena, width);
  for (uint32_t b = 0; b < width; ++b) {
    uint32_t sbit = start + b;
    uint32_t sw = sbit / 64, sb = sbit % 64;
    uint32_t dw = b / 64, db = b % 64;
    if (sw < src.nwords) {
      if ((src.words[sw].aval >> sb) & 1ull)
        out.words[dw].aval |= uint64_t{1} << db;
      if ((src.words[sw].bval >> sb) & 1ull)
        out.words[dw].bval |= uint64_t{1} << db;
    }
  }
  return out;
}

struct WidenedStreamLayout {
  const Logic4Vec& widened;
  uint32_t n_elems;
  uint32_t total_w;
  uint32_t elem_w;
};

static void PopulateQueueFromWidenedStream(QueueObject* queue,
                                           const WidenedStreamLayout& layout,
                                           Arena& arena) {
  queue->elements.clear();
  queue->elements.reserve(layout.n_elems);
  for (uint32_t i = 0; i < layout.n_elems; ++i) {
    uint32_t src_start = layout.total_w - (i + 1) * layout.elem_w;
    queue->elements.push_back(AsQueueElement(
        *queue,
        ExtractWidenedSlice(layout.widened, src_start, layout.elem_w, arena),
        arena));
  }
  queue->AssignFreshIds();
  ++queue->generation;
}

void StreamIntoQueue(QueueObject* queue, const Logic4Vec& stream,
                     SourceLoc bound_loc, SimContext& ctx, Arena& arena) {
  uint32_t stream_w = stream.width;
  uint32_t elem_w =
      queue->elem_width != 0 ? queue->elem_width : (stream_w + 7) / 8 * 8;
  if (stream_w == 0) {
    queue->elements.clear();
    queue->element_ids.clear();
    ++queue->generation;
    return;
  }
  uint32_t n_elems = (stream_w + elem_w - 1) / elem_w;
  uint32_t total_w = n_elems * elem_w;
  Logic4Vec widened = RightPadStreamToWidth(stream, stream_w, total_w, arena);
  PopulateQueueFromWidenedStream(
      queue, WidenedStreamLayout{widened, n_elems, total_w, elem_w}, arena);
  EnforceQueueBound(queue, "streaming assignment", bound_loc, ctx);
}

bool TryStreamingConcatToQueueTarget(const Stmt* stmt, SimContext& ctx,
                                     Arena& arena) {
  ClassObject* owner = nullptr;
  QueueObject* queue = FindWrittenQueueOfBase(stmt->lhs, ctx, arena, &owner);
  if (!queue) return false;

  StreamIntoQueue(queue, EvalExpr(stmt->rhs, ctx, arena),
                  stmt->rhs->range.start, ctx, arena);
  AnnounceQueueChange(stmt->lhs, owner, ctx);
  return true;
}

}  // namespace delta
