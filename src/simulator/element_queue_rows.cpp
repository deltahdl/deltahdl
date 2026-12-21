#include "simulator/element_queue_rows.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <numeric>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_array_internal.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

static std::vector<uint32_t> InnerSizesOf(const QueueObject& q) {
  std::vector<uint32_t> sizes;
  if (!q.elements_are_queues) return sizes;
  sizes.reserve(q.element_inner_dims.size() + 1);
  sizes.push_back(q.element_array_size);
  for (const FixedDimShape& dim : q.element_inner_dims)
    sizes.push_back(dim.size);
  return sizes;
}

static void FillLevel(QueueObject* q, std::span<const uint32_t> dims,
                      std::span<const Logic4Vec> leaves, Arena& arena) {
  q->elements.clear();
  q->element_queues.clear();
  q->elements.reserve(dims[0]);
  if (dims.size() == 1) {
    for (const Logic4Vec& leaf : leaves.first(dims[0]))
      q->elements.push_back(
          OwnRhsWords(SizedForQueueElement(*q, leaf, arena), arena));
    q->AssignFreshIds();
    return;
  }
  for (uint32_t i = 0; i < dims[0]; ++i)
    q->elements.push_back(NonexistentQueueElement(q, arena));
  q->AssignFreshIds();
  const size_t kStride = leaves.size() / dims[0];
  for (uint32_t i = 0; i < dims[0]; ++i) {
    QueueObject* row = DefaultElementQueue(*q, arena);
    FillLevel(row, dims.subspan(1), leaves.subspan(i * kStride, kStride),
              arena);
    q->element_queues[q->ElementQueueKeyAt(i)] = row;
  }
}

bool FillRowsFromLeaves(QueueObject* q, const std::vector<uint32_t>& dims,
                        const std::vector<Logic4Vec>& leaves, Arena& arena) {
  const std::vector<uint32_t> kInner = InnerSizesOf(*q);
  if (dims.size() < 2 ||
      !std::equal(dims.begin() + 1, dims.end(), kInner.begin(), kInner.end()) ||
      std::accumulate(dims.begin(), dims.end(), size_t{1},
                      [](size_t acc, uint32_t d) { return acc * d; }) !=
          leaves.size())
    return false;
  FillLevel(q, dims, leaves, arena);
  ++q->generation;
  return true;
}

static bool PlainFixedArrayOf(const Expr* src, SimContext& ctx, Arena& arena,
                              std::string& prefix, ArrayInfo& info) {
  if (src->kind == ExprKind::kIdentifier ||
      src->kind == ExprKind::kMemberAccess) {
    const std::string_view kKey = src->kind == ExprKind::kIdentifier
                                      ? src->text
                                      : ArrayRootKey(src, arena);
    const ArrayInfo* found = ctx.FindArrayInfo(kKey);
    if (found == nullptr) return false;
    prefix = std::string(kKey);
    info = *found;
  } else if (src->kind != ExprKind::kSelect ||
             !ResolveSubarraySelect(src, ctx, arena, prefix, info)) {
    return false;
  }
  return true;
}

static bool FillRowsFromMember(QueueObject* q, const Expr* src, SimContext& ctx,
                               Arena& arena) {
  size_t depth = 0;
  const StructFieldInfo* field = MemberArrayOperand(src, ctx, depth);
  if (field == nullptr) return false;
  std::vector<uint32_t> dims;
  for (size_t d = depth; d < field->elem_dims.size(); ++d)
    dims.push_back(MemberLeafCount(*field, d) / MemberLeafCount(*field, d + 1));
  std::vector<Logic4Vec> leaves;
  CollectMemberArrayLeaves(src, ctx, arena, leaves);
  return FillRowsFromLeaves(q, dims, leaves, arena);
}

bool FillRowsFromFixedArray(QueueObject* q, const Expr* src, SimContext& ctx,
                            Arena& arena) {
  if (FillRowsFromMember(q, src, ctx, arena)) return true;
  std::string prefix;
  ArrayInfo info;
  if (!PlainFixedArrayOf(src, ctx, arena, prefix, info)) return false;
  std::vector<Logic4Vec> leaves;
  CollectArrayLeaves(prefix, info, ctx, leaves);
  return FillRowsFromLeaves(q, info.dim_sizes, leaves, arena);
}

static void ReportPartialRows(const Expr* cast, uint32_t width,
                              size_t row_width, SimContext& ctx) {
  ctx.GetDiag().Error(
      cast->range.start,
      std::format("bit-stream cast to '{}': the {}-bit source is no whole "
                  "number of its {}-bit elements",
                  CastTypeKey(cast, ctx), width, row_width),
      Subclause("6.24.3"));
}

bool StreamCastIntoQueue(QueueObject* q, const Expr* src, SimContext& ctx,
                         Arena& arena) {
  if (src->kind != ExprKind::kCast ||
      src->lhs->kind == ExprKind::kAssignmentPattern ||
      src->lhs->kind == ExprKind::kStringLiteral || q->elem_width == 0 ||
      q->holds_class_handles)
    return false;
  const Logic4Vec kStream = IsUnboundedArrayCast(src, ctx)
                                ? EvalExpr(src, ctx, arena)
                                : BitStreamSource(src, ctx, arena);
  const uint32_t kWidth = q->elem_width;
  std::vector<Logic4Vec> leaves;
  leaves.reserve(kStream.width / kWidth);
  for (uint32_t at = kStream.width; at >= kWidth; at -= kWidth)
    leaves.push_back(ExtractBitField(arena, kStream, at - kWidth, kWidth));
  std::vector<uint32_t> dims = InnerSizesOf(*q);
  const size_t kRowLeaves =
      std::accumulate(dims.begin(), dims.end(), size_t{1},
                      [](size_t acc, uint32_t d) { return acc * d; });
  dims.insert(dims.begin(), static_cast<uint32_t>(leaves.size() / kRowLeaves));
  if (q->elements_are_queues) {
    if (!FillRowsFromLeaves(q, dims, leaves, arena) ||
        kStream.width % kWidth != 0)
      ReportPartialRows(src, kStream.width, kRowLeaves * kWidth, ctx);
    return true;
  }
  q->elements.clear();
  for (const Logic4Vec& leaf : leaves)
    q->elements.push_back(OwnRhsWords(leaf, arena));
  q->AssignFreshIds();
  ++q->generation;
  return true;
}

void CollectElementQueueLeaves(const QueueObject& q, Arena& arena,
                               std::vector<Logic4Vec>& out) {
  if (!q.elements_are_queues) {
    out.insert(out.end(), q.elements.begin(), q.elements.end());
    return;
  }
  for (size_t pos = 0; pos < q.elements.size(); ++pos)
    CollectElementQueueLeaves(*ElementQueueOrDefault(q, pos, arena), arena,
                              out);
}

ReturnedAggregate AggregateOfElementQueue(const QueueObject& q, Arena& arena) {
  std::vector<Logic4Vec> leaves;
  CollectElementQueueLeaves(q, arena, leaves);
  std::vector<uint32_t> dims;
  if (q.elements_are_queues) {
    dims = InnerSizesOf(q);
    dims.insert(dims.begin(), static_cast<uint32_t>(q.elements.size()));
  }
  return ReturnedAggregate{.elements = std::move(leaves),
                           .elem_width = q.elem_width,
                           .lo = static_cast<uint32_t>(q.index_lo),
                           .is_descending = q.index_descending,
                           .is_4state = q.is_4state,
                           .elem_layout = nullptr,
                           .dim_los = {},
                           .dim_sizes = std::move(dims),
                           .dim_descending = {},
                           .assoc = nullptr};
}

}  // namespace delta
