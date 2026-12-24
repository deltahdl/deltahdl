#include "simulator/returned_rows.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <ranges>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/element_queue_rows.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

namespace {

struct ReturnedRows {
  size_t start = 0;
  size_t count = 1;
  bool in_range = true;
};

ReturnedRows RowsAtIndex(const ReturnedAggregate& returned,
                         const Logic4Vec& index) {
  ReturnedRows rows;
  for (size_t m = 0; m < returned.dim_sizes.size(); ++m) {
    const int64_t kSize = returned.dim_sizes[m];
    if (m > 0) {
      rows.count *= static_cast<size_t>(kSize);
      continue;
    }
    const int64_t kLo = static_cast<int32_t>(returned.dim_los[m]);
    const int64_t kAt = SelectBoundValue(index);
    const int64_t kPos =
        returned.dim_descending[m] ? kLo + kSize - 1 - kAt : kAt - kLo;
    if (!index.IsKnown() || kPos < 0 || kPos >= kSize) rows.in_range = false;
    rows.start =
        rows.start * static_cast<size_t>(kSize) + static_cast<size_t>(kPos);
  }
  rows.start *= rows.count;
  return rows;
}

}  // namespace

static std::vector<Logic4Vec> ElementsOfRow(const ReturnedAggregate& returned,
                                            const Logic4Vec& index,
                                            Arena& arena) {
  const size_t kSize = returned.elements.size();
  const ReturnedRows kRows = RowsAtIndex(returned, index);
  const size_t kFirst = kRows.in_range ? std::min(kRows.start, kSize) : kSize;
  const size_t kLast = std::min(kFirst + kRows.count, kSize);
  std::vector<Logic4Vec> out(
      returned.elements.begin() + static_cast<std::ptrdiff_t>(kFirst),
      returned.elements.begin() + static_cast<std::ptrdiff_t>(kLast));
  out.resize(kRows.count, MissingElementOf(returned, arena));
  return out;
}

template <typename T>
static std::vector<T> InnerDims(const std::vector<T>& dims) {
  const auto kInner = dims | std::views::drop(1);
  return std::vector<T>(kInner.begin(), kInner.end());
}

static const QueueObject* RowOfQueue(const QueueObject& rows, const Expr* index,
                                     SimContext& ctx, Arena& arena) {
  bool unknown = false;
  const auto kPos = static_cast<size_t>(
      QueueElementIndex(index, &rows, ctx, arena, &unknown));
  return unknown || kPos >= rows.elements.size()
             ? DefaultElementQueue(rows, arena)
             : ElementQueueOrDefault(rows, kPos, arena);
}

ReturnedAggregate RowOfReturned(const ReturnedAggregate& whole,
                                const Expr* index, SimContext& ctx,
                                Arena& arena) {
  if (whole.rows != nullptr) {
    return AggregateOfElementQueue(*RowOfQueue(*whole.rows, index, ctx, arena),
                                   arena);
  }
  ReturnedAggregate row;
  row.elem_width = whole.elem_width;
  row.is_4state = whole.is_4state;
  row.dim_los = InnerDims(whole.dim_los);
  row.dim_sizes = InnerDims(whole.dim_sizes);
  row.dim_descending = InnerDims(whole.dim_descending);
  row.elements = ElementsOfRow(whole, EvalExpr(index, ctx, arena), arena);
  return row;
}

void FillFromReturned(QueueObject* q, const ReturnedAggregate& returned,
                      Arena& arena) {
  if (returned.rows != nullptr) {
    ReplaceQueueContents(q, *returned.rows, arena);
  } else if (!FillRowsFromLeaves(q, returned.dim_sizes, returned.elements,
                                 arena)) {
    q->elements.clear();
    for (const Logic4Vec& value : returned.elements) {
      q->elements.push_back(
          OwnRhsWords(SizedForQueueElement(*q, value, arena), arena));
    }
    q->AssignFreshIds();
  }
  ++q->generation;
}

static ReturnedAggregate CaptureArrayRows(std::string_view name,
                                          const ArrayInfo& info,
                                          SimContext& ctx, Arena& arena) {
  ReturnedAggregate agg;
  agg.elem_width = info.elem_width;
  agg.is_4state = info.is_4state;
  agg.dim_los = info.dim_los;
  agg.dim_sizes = info.dim_sizes;
  agg.dim_descending = info.dim_descending;
  CollectArrayLeaves(name, info, ctx, agg.elements);
  for (auto& elem : agg.elements) elem = OwnRhsWords(elem, arena);
  return agg;
}

static std::optional<ReturnedAggregate> CaptureAssoc(const Expr* returned,
                                                     SimContext& ctx,
                                                     Arena& arena) {
  const AssocArrayObject* aa = FindAssocArrayOfBase(returned, ctx, arena);
  if (aa == nullptr) return std::nullopt;
  auto* copy = arena.Create<AssocArrayObject>(*aa);
  for (auto& entry : copy->int_data)
    entry.second = OwnRhsWords(entry.second, arena);
  for (auto& entry : copy->str_data)
    entry.second = OwnRhsWords(entry.second, arena);
  ReturnedAggregate agg;
  agg.elem_width = aa->elem_width;
  agg.is_4state = aa->is_4state;
  agg.assoc = copy;
  return agg;
}

static void CaptureElements(const Expr* returned, SimContext& ctx, Arena& arena,
                            ReturnedAggregate& agg) {
  CollectQueueElements(returned, ctx, arena, agg.elements);
  for (auto& elem : agg.elements) elem = OwnRhsWords(elem, arena);
  if (returned->kind == ExprKind::kIdentifier)
    agg.elem_layout = StructLayoutOfName(returned->text, ctx);
}

static std::optional<ReturnedAggregate> CaptureFixedArray(const Expr* returned,
                                                          SimContext& ctx,
                                                          Arena& arena) {
  if (returned->kind != ExprKind::kIdentifier) return std::nullopt;
  const ArrayInfo* info = ctx.FindArrayInfo(returned->text);
  if (info == nullptr || info->is_dynamic || info->is_queue) {
    return std::nullopt;
  }
  if (info->dim_los.size() > 1) {
    return CaptureArrayRows(returned->text, *info, ctx, arena);
  }
  ReturnedAggregate agg;
  agg.elem_width = info->elem_width;
  agg.is_4state = info->is_4state;
  agg.lo = info->lo;
  agg.is_descending = info->is_descending;
  CaptureElements(returned, ctx, arena, agg);
  return agg;
}

std::optional<ReturnedAggregate> CaptureAggregate(const Expr* returned,
                                                  SimContext& ctx,
                                                  Arena& arena) {
  if (returned == nullptr || (returned->kind != ExprKind::kIdentifier &&
                              returned->kind != ExprKind::kMemberAccess)) {
    return std::nullopt;
  }
  if (auto assoc = CaptureAssoc(returned, ctx, arena)) return assoc;
  const QueueObject* q = FindQueueOfBase(returned, ctx, arena);
  if (q == nullptr) return CaptureFixedArray(returned, ctx, arena);
  if (q->elements_are_queues) return AggregateOfElementQueue(*q, arena);
  ReturnedAggregate agg;
  agg.elem_width = q->elem_width;
  agg.is_4state = q->is_4state;
  CaptureElements(returned, ctx, arena, agg);
  return agg;
}

}  // namespace delta
