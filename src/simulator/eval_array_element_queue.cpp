#include "simulator/eval_array_element_queue.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/assoc_element.h"
#include "simulator/assoc_index.h"
#include "simulator/element_queue_rows.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_internal.h"
#include "simulator/eval_class_element_queue.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/evaluation.h"
#include "simulator/pattern_type_key.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/subarray_placement.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct ElementQueueShape {
  uint32_t width;
  bool is_4state;
  bool is_signed;
  bool handles;
  ElementKind kind;
  uint32_t levels;
  uint32_t fixed_size = 0;
  int64_t fixed_lo = 0;
  bool fixed_descending = false;
  std::vector<FixedDimShape> inner = {};
  const PatternKeySubject* subject = nullptr;
  uint32_t dynamic_levels = 0;
};

ElementQueueShape ShapeOf(const QueueObject& outer) {
  return {outer.elem_width,
          outer.is_4state,
          outer.is_signed,
          outer.holds_class_handles,
          outer.element_kind,
          outer.nested_queue_levels,
          outer.element_array_size,
          outer.element_array_lo,
          outer.element_array_descending,
          outer.element_inner_dims,
          outer.element_subject,
          outer.dynamic_levels >> 1U};
}

ElementQueueShape ShapeOf(const AssocArrayObject& aa) {
  return {aa.elem_width,
          aa.is_4state,
          aa.is_signed,
          aa.element_queue_handles,
          aa.element_kind,
          aa.nested_queue_levels,
          aa.element_array_size,
          aa.element_array_lo,
          aa.element_array_descending,
          aa.element_inner_dims,
          aa.element_subject,
          aa.element_dynamic_levels};
}

void FitToFixedSize(QueueObject* q, uint32_t size, Arena& arena) {
  q->fixed_size = size;
  if (size == 0) return;
  if (q->elements.size() > size) q->elements.resize(size);
  while (q->elements.size() < size) {
    q->elements.push_back(q->is_4state
                              ? MakeAllX(arena, q->elem_width)
                              : MakeLogic4VecVal(arena, q->elem_width, 0));
  }
}

QueueObject* NewElementQueue(const ElementQueueShape& shape, Arena& arena) {
  auto* q = arena.Create<QueueObject>();
  q->elem_width = shape.width;
  q->is_4state = shape.is_4state;
  q->is_signed = shape.is_signed;
  q->holds_class_handles = shape.handles;
  q->element_kind = shape.kind;
  q->elements_are_queues = shape.levels > 0;
  q->nested_queue_levels = shape.levels > 0 ? shape.levels - 1 : 0;
  q->dynamic_levels = shape.dynamic_levels;
  q->index_lo = shape.fixed_lo;
  q->index_descending = shape.fixed_descending;
  q->element_subject = shape.subject;
  if (!shape.inner.empty()) {
    q->element_array_size = shape.inner[0].size;
    q->element_array_lo = shape.inner[0].lo;
    q->element_array_descending = shape.inner[0].descending;
    q->element_inner_dims.assign(shape.inner.begin() + 1, shape.inner.end());
  }
  FitToFixedSize(q, shape.fixed_size, arena);
  q->AllocateIdsForAppended();
  return q;
}

const QueueObject* ElementQueueAt(const QueueObject& outer, size_t pos) {
  auto it = outer.element_queues.find(outer.ElementQueueKeyAt(pos));
  return it == outer.element_queues.end() ? nullptr : it->second;
}

QueueObject* CopyElementQueue(const QueueObject* src,
                              const ElementQueueShape& shape, Arena& arena) {
  if (src == nullptr) return NewElementQueue(shape, arena);
  ElementQueueShape empty = shape;
  empty.fixed_size = 0;
  QueueObject* copy = NewElementQueue(empty, arena);
  for (const Logic4Vec& value : src->elements)
    copy->elements.push_back(OwnRhsWords(value, arena));
  FitToFixedSize(copy, shape.fixed_size, arena);
  copy->AllocateIdsForAppended();
  for (size_t i = 0; copy->elements_are_queues && i < copy->elements.size();
       ++i) {
    copy->element_queues[copy->ElementQueueKeyAt(i)] =
        CopyElementQueue(ElementQueueAt(*src, i), ShapeOf(*copy), arena);
  }
  return copy;
}

template <typename Key>
struct KeyedEntries {
  std::map<Key, Logic4Vec>& data;
  std::map<Key, QueueObject*>& queues;
};

template <typename Key>
QueueObject* AssocElementQueue(AssocArrayObject* aa, KeyedEntries<Key> entries,
                               const Key& key, bool allocate, Arena& arena) {
  if (entries.data.count(key) == 0) {
    QueueObject* fresh =
        CopyElementQueue(aa->default_element_queue, ShapeOf(*aa), arena);
    if (!allocate) return fresh;
    entries.data.emplace(key, AssocAllocValue(aa, arena));
    entries.queues[key] = fresh;
    return fresh;
  }
  QueueObject*& q = entries.queues[key];
  if (q == nullptr) q = NewElementQueue(ShapeOf(*aa), arena);
  return q;
}

static void WarnAssocElementMiss(const AssocArrayObject* aa, bool present,
                                 const Expr* sel, SimContext& ctx) {
  if (present || aa->has_default) return;
  std::string name;
  BuildLhsName(sel->base, name);
  ctx.GetDiag().Warning(sel->index->range.start,
                        "associative array '" +
                            std::string(WithoutScopeMark(name)) +
                            "': read of non-existent index",
                        Subclause("7.8.6"));
}

QueueObject* OfAssocElement(AssocArrayObject* aa, const Expr* sel,
                            SimContext& ctx, Arena& arena, bool allocate) {
  Logic4Vec idx = EvalExpr(sel->index, ctx, arena);
  if (aa->is_string_key) {
    std::string key = AssocStringKey(idx);
    if (!allocate)
      WarnAssocElementMiss(aa, aa->str_data.count(key) != 0, sel, ctx);
    return AssocElementQueue(
        aa, KeyedEntries<std::string>{aa->str_data, aa->str_element_queues},
        key, allocate, arena);
  }
  if (HasUnknownBits(idx)) return nullptr;
  AssocIndex key =
      AssocIntKey(idx, aa->is_wildcard, aa->index_width, aa->is_index_signed);
  if (!allocate)
    WarnAssocElementMiss(aa, aa->int_data.count(key) != 0, sel, ctx);
  return AssocElementQueue(
      aa, KeyedEntries<AssocIndex>{aa->int_data, aa->int_element_queues}, key,
      allocate, arena);
}

QueueObject* OfQueueElement(QueueObject* outer, const Expr* sel,
                            SimContext& ctx, Arena& arena) {
  ctx.PushScope();
  auto* last = ctx.CreateLocalVariable("$", 32);
  last->value = MakeLogic4VecVal(
      arena, 32, outer->elements.empty() ? 0 : outer->elements.size() - 1);
  Logic4Vec idx = EvalExpr(sel->index, ctx, arena);
  ctx.PopScope();
  if (HasUnknownBits(idx)) return nullptr;
  const auto kPos =
      static_cast<uint64_t>(outer->PositionOf(SelectBoundValue(idx)));
  if (kPos >= outer->elements.size()) return nullptr;
  return ElementQueueAtPos(outer, kPos, arena);
}

void AppendItem(QueueObject* q, const Expr* item, SimContext& ctx,
                Arena& arena) {
  if (const QueueObject* src = FindQueueOfBase(item, ctx, arena)) {
    std::vector<Logic4Vec> elems = src->elements;
    SizeAndOwnQueueElements(*q, elems, arena);
    q->elements.insert(q->elements.end(), elems.begin(), elems.end());
    return;
  }
  const std::string_view kKey = item->kind == ExprKind::kIdentifier
                                    ? ArrayRootKey(item, arena)
                                    : std::string_view();
  const ArrayInfo* info = kKey.empty() ? nullptr : ctx.FindArrayInfo(kKey);
  if (info != nullptr) {
    for (const Logic4Vec& e : CollectVecElements(kKey, *info, ctx, arena))
      q->elements.push_back(
          OwnRhsWords(SizedForQueueElement(*q, e, arena), arena));
    return;
  }
  std::vector<Logic4Vec> elems;
  if (CollectPoppedArray(item, ctx, arena, elems) ||
      ((item->kind == ExprKind::kSelect ||
        item->kind == ExprKind::kMemberAccess) &&
       CollectArrayItemElements(item, ctx, arena, elems))) {
    for (const Logic4Vec& e : elems)
      q->elements.push_back(
          OwnRhsWords(SizedForQueueElement(*q, e, arena), arena));
    return;
  }
  q->elements.push_back(
      SizedForQueueElement(*q, EvalExpr(item, ctx, arena), arena));
}

static std::string FixedRootKey(const Expr* root) {
  if (root->kind == ExprKind::kIdentifier) return std::string(root->text);
  return PackageQueueKey(root);
}

QueueObject* OfFixedElement(const Expr* sel, SimContext& ctx, Arena& arena) {
  std::string suffix;
  const Expr* at = sel;
  for (; at->kind == ExprKind::kSelect; at = at->base) {
    Logic4Vec idx = EvalExpr(at->index, ctx, arena);
    if (HasUnknownBits(idx)) return nullptr;
    suffix.insert(0, "[" + std::to_string(idx.ToUint64()) + "]");
  }
  return ctx.FindQueue(FixedRootKey(at) + suffix);
}

static bool SelectsFixedElementQueue(const Expr* sel, SimContext& ctx) {
  size_t depth = 0;
  const Expr* root = sel;
  for (; root->kind == ExprKind::kSelect; root = root->base) ++depth;
  const std::string kRoot = FixedRootKey(root);
  if (kRoot.empty()) return false;
  const ArrayInfo* info = ctx.FindArrayInfo(kRoot);
  return info != nullptr && info->elements_are_queues &&
         depth == std::max<size_t>(info->dim_sizes.size(), 1);
}

bool IsKeyedPattern(const Expr* item) {
  return item->kind == ExprKind::kAssignmentPattern &&
         !item->pattern_keys.empty();
}

SubarrayFallback KeyedFallback(const Expr* item, const ElementQueueShape& shape,
                               SimContext& ctx, Arena& arena) {
  if (shape.fixed_size == 0 || !IsKeyedPattern(item))
    return {nullptr, false, shape.width, false, std::nullopt};
  SubarrayFallback fallback =
      FallbackFor(item, {shape.inner, shape.subject, shape.width}, ctx, arena);
  if (fallback.value == nullptr) fallback.value = item->elements.front();
  return fallback;
}

const Expr* PositionalItems(const Expr* item, const ElementQueueShape& shape,
                            Expr* fallback, SimContext& ctx, Arena& arena) {
  const uint32_t kSize = shape.fixed_size;
  if (kSize == 0 || !IsKeyedPattern(item)) return item;
  auto* positional = arena.Create<Expr>(*item);
  positional->pattern_keys.clear();
  positional->elements.clear();
  positional->elements.reserve(kSize);
  for (uint32_t i = 0; i < kSize; ++i) {
    const int64_t kIndex = shape.fixed_descending
                               ? shape.fixed_lo + kSize - 1 - i
                               : shape.fixed_lo + i;
    const Expr* chosen =
        IndexKeyedItem(item, static_cast<uint32_t>(kIndex), ctx, arena);
    auto found = std::ranges::find(item->elements, chosen);
    positional->elements.push_back(found != item->elements.end() ? *found
                                                                 : fallback);
  }
  return positional;
}

void AppendListedItems(QueueObject* q, const Expr* item,
                       SubarrayFallback& fallback, SimContext& ctx,
                       Arena& arena) {
  for (const Expr* element : SpreadPatternItems(item, ctx, arena)) {
    if (fallback.spread && element == fallback.value) {
      const std::optional<Logic4Vec>& cast = LeafCastOf(fallback, ctx, arena);
      if (cast) {
        q->elements.push_back(SizedForQueueElement(*q, *cast, arena));
        continue;
      }
    }
    AppendItem(q, element, ctx, arena);
  }
}

QueueObject* FilledElementQueue(const ElementQueueShape& shape,
                                const Expr* item, SimContext& ctx,
                                Arena& arena) {
  ElementQueueShape open = shape;
  open.fixed_size = 0;
  QueueObject* q = NewElementQueue(open, arena);
  item = UnwrapTypedPattern(item);
  SubarrayFallback fallback = KeyedFallback(item, shape, ctx, arena);
  item = PositionalItems(item, shape, fallback.value, ctx, arena);
  if (!StreamCastIntoQueue(q, item, ctx, arena) &&
      !FillQueueOfQueues(q, item, ctx, arena)) {
    bool listed = item->kind == ExprKind::kConcatenation ||
                  (item->kind == ExprKind::kAssignmentPattern &&
                   item->pattern_keys.empty());
    if (listed) {
      AppendListedItems(q, item, fallback, ctx, arena);
    } else {
      AppendItem(q, item, ctx, arena);
    }
  }
  FitToFixedSize(q, shape.fixed_size, arena);
  q->AllocateIdsForAppended();
  return q;
}

}  // namespace

QueueObject* ElementQueueFromItem(const QueueObject* outer, const Expr* item,
                                  SimContext& ctx, Arena& arena) {
  return FilledElementQueue(ShapeOf(*outer), item, ctx, arena);
}

QueueObject* AssocElementQueueFromItem(const AssocArrayObject& aa,
                                       const Expr* item, SimContext& ctx,
                                       Arena& arena) {
  return FilledElementQueue(ShapeOf(aa), item, ctx, arena);
}

static void ResetToPlaceholders(QueueObject* q, size_t count, Arena& arena) {
  q->elements.clear();
  q->element_queues.clear();
  for (size_t i = 0; i < count; ++i)
    q->elements.push_back(NonexistentQueueElement(q, arena));
  q->AssignFreshIds();
}

const QueueObject* ElementQueueOrDefault(const QueueObject& outer, size_t pos,
                                         Arena& arena) {
  if (const QueueObject* q = ElementQueueAt(outer, pos)) return q;
  return NewElementQueue(ShapeOf(outer), arena);
}

void CopyElementQueues(const QueueObject& src, QueueObject* dst, Arena& arena) {
  for (size_t i = 0; i < dst->elements.size(); ++i) {
    dst->element_queues[dst->ElementQueueKeyAt(i)] =
        CopyElementQueue(ElementQueueAt(src, i), ShapeOf(*dst), arena);
  }
}

void ReplaceQueueContents(QueueObject* dst, const QueueObject& src,
                          Arena& arena) {
  dst->elements.clear();
  dst->elements.reserve(src.elements.size());
  for (const Logic4Vec& value : src.elements)
    dst->elements.push_back(OwnRhsWords(value, arena));
  dst->AssignFreshIds();
  dst->element_queues.clear();
  if (dst->elements_are_queues) CopyElementQueues(src, dst, arena);
}

static void InstallElementCopies(QueueObject* q,
                                 const std::vector<QueueObject*>& copies,
                                 Arena& arena) {
  ResetToPlaceholders(q, copies.size(), arena);
  for (size_t i = 0; i < copies.size(); ++i)
    q->element_queues[q->ElementQueueKeyAt(i)] = copies[i];
}

struct SubarraySource {
  const ArrayInfo& info;
  SimContext& ctx;
  Arena& arena;
};

static QueueObject* CopySubarray(const SubarraySource& src,
                                 const std::string& prefix, size_t dim,
                                 const ElementQueueShape& shape) {
  ElementQueueShape empty = shape;
  empty.fixed_size = 0;
  QueueObject* element = NewElementQueue(empty, src.arena);
  ArrayInfo level;
  level.lo = src.info.dim_los[dim];
  level.size = src.info.dim_sizes[dim];
  level.elem_width = src.info.elem_width;
  level.is_4state = src.info.is_4state;
  bool is_last = dim + 1 == src.info.dim_sizes.size();
  for (const Logic4Vec& value :
       CollectVecElements(prefix, level, src.ctx, src.arena)) {
    element->elements.push_back(
        is_last ? OwnRhsWords(SizedForQueueElement(*element, value, src.arena),
                              src.arena)
                : NonexistentQueueElement(element, src.arena));
  }
  FitToFixedSize(element, shape.fixed_size, src.arena);
  element->AllocateIdsForAppended();
  for (uint32_t j = 0; !is_last && j < level.size; ++j) {
    element->element_queues[element->ElementQueueKeyAt(j)] =
        CopySubarray(src, prefix + "[" + std::to_string(level.lo + j) + "]",
                     dim + 1, ShapeOf(*element));
  }
  return element;
}

static bool FillQueueFromLocatorRows(QueueObject* q, const Expr* rhs,
                                     SimContext& ctx, Arena& arena) {
  LocatorRows rows;
  if (!TryCollectLocatorRows(rhs, ctx, arena, rows)) return false;
  ElementQueueShape shape = ShapeOf(*q);
  std::vector<QueueObject*> copies;
  copies.reserve(rows.offsets.size());
  for (uint32_t offset : rows.offsets) {
    if (rows.queue != nullptr) {
      copies.push_back(
          CopyElementQueue(ElementQueueAt(*rows.queue, offset), shape, arena));
      continue;
    }
    std::string subarray = std::string(rows.array_name) + "[" +
                           std::to_string(rows.info->dim_los[0] + offset) + "]";
    copies.push_back(CopySubarray(SubarraySource{*rows.info, ctx, arena},
                                  subarray, 1, shape));
  }
  InstallElementCopies(q, copies, arena);
  return true;
}

static uint32_t QueueLevels(const QueueObject& q) {
  return q.elements_are_queues ? q.nested_queue_levels + 1 : 0;
}

static ElementQueueShape ShapeAsElement(const QueueObject& leaf) {
  std::vector<FixedDimShape> inner;
  if (leaf.element_array_size > 0) {
    inner.push_back({.size = leaf.element_array_size,
                     .lo = leaf.element_array_lo,
                     .descending = leaf.element_array_descending});
    inner.insert(inner.end(), leaf.element_inner_dims.begin(),
                 leaf.element_inner_dims.end());
  }
  return {.width = leaf.elem_width,
          .is_4state = leaf.is_4state,
          .is_signed = leaf.is_signed,
          .handles = leaf.holds_class_handles,
          .kind = leaf.element_kind,
          .levels = QueueLevels(leaf),
          .fixed_size = 0,
          .fixed_lo = leaf.index_lo,
          .fixed_descending = leaf.index_descending,
          .inner = std::move(inner),
          .subject = leaf.element_subject,
          .dynamic_levels = leaf.dynamic_levels};
}

bool FillElementArrayByKey(QueueObject* q, const Expr* pattern, SimContext& ctx,
                           Arena& arena) {
  if (q->fixed_size == 0 || !IsKeyedPattern(pattern)) return false;
  ElementQueueShape shape = ShapeAsElement(*q);
  shape.fixed_size = q->fixed_size;
  ReplaceQueueContents(q, *FilledElementQueue(shape, pattern, ctx, arena),
                       arena);
  return true;
}

bool NarrowToSlice(const Expr* sel, SimContext& ctx, Arena& arena,
                   ArrayInfo& info) {
  const auto [kLo, kCount] = SelectRange(sel, ctx, arena);
  const bool kMulti = !info.dim_sizes.empty();
  const uint32_t kFirstLo = kMulti ? info.dim_los[0] : info.lo;
  const uint32_t kFirstSize = kMulti ? info.dim_sizes[0] : info.size;
  if (kLo < kFirstLo || kLo + kCount > kFirstLo + kFirstSize) return false;
  info.lo = kLo;
  info.size = kCount;
  if (kMulti) {
    info.dim_los[0] = kLo;
    info.dim_sizes[0] = kCount;
  }
  return true;
}

static bool NamedArrayInfo(std::string_view key, SimContext& ctx,
                           std::string& prefix, ArrayInfo& info) {
  const ArrayInfo* found = ctx.FindArrayInfo(key);
  if (found == nullptr) return false;
  prefix = std::string(key);
  info = *found;
  return true;
}

static bool FixedQueueArrayOf(const Expr* e, SimContext& ctx, Arena& arena,
                              std::string& prefix, ArrayInfo& info) {
  bool named = false;
  if (e->kind == ExprKind::kIdentifier) {
    named = NamedArrayInfo(e->text, ctx, prefix, info);
  } else if (e->kind == ExprKind::kMemberAccess) {
    named = NamedArrayInfo(ArrayRootKey(e, arena), ctx, prefix, info);
  } else if (e->kind == ExprKind::kSelect && e->index_end != nullptr) {
    named = FixedQueueArrayOf(e->base, ctx, arena, prefix, info) &&
            NarrowToSlice(e, ctx, arena, info);
  } else if (e->kind == ExprKind::kSelect) {
    named = ResolveSubarraySelect(e, ctx, arena, prefix, info);
  }
  return named && info.elements_are_queues;
}

namespace {
struct ElementQueueSource {
  std::vector<const QueueObject*> queues;
  uint32_t levels = 0;
};
}  // namespace

static bool FixedArraySource(const Expr* e, SimContext& ctx, Arena& arena,
                             ElementQueueSource& out) {
  std::string prefix;
  ArrayInfo info;
  if (!FixedQueueArrayOf(e, ctx, arena, prefix, info)) return false;
  const uint32_t kCount = ArrayElementCount(info);
  out.queues.reserve(kCount);
  for (uint32_t k = 0; k < kCount; ++k)
    out.queues.push_back(ctx.FindQueue(prefix + ArrayElementSuffixAt(info, k)));
  out.levels = QueueLevels(*out.queues.front());
  return true;
}

static bool QueueSource(const Expr* e, SimContext& ctx, Arena& arena,
                        ElementQueueSource& out) {
  const bool kSlice = e->kind == ExprKind::kSelect && e->index_end != nullptr;
  if (!kSlice && e->kind != ExprKind::kIdentifier &&
      e->kind != ExprKind::kMemberAccess)
    return false;
  QueueObject* q = FindQueueOfBase(kSlice ? e->base : e, ctx, arena);
  if (q == nullptr || !q->elements_are_queues) return false;
  if (kSlice) {
    for (size_t pos : QueueSlicePositions(e, q, ctx, arena))
      out.queues.push_back(ElementQueueAt(*q, pos));
  } else {
    for (size_t i = 0; i < q->elements.size(); ++i)
      out.queues.push_back(ElementQueueAt(*q, i));
  }
  out.levels = q->nested_queue_levels;
  return true;
}

static bool ClassQueueArrayOf(const Expr* e, SimContext& ctx, Arena& arena,
                              ClassArrayRef& ref, ArrayInfo& info) {
  if (e->kind == ExprKind::kSelect && e->index_end != nullptr)
    return ClassQueueArrayOf(e->base, ctx, arena, ref, info) &&
           NarrowToSlice(e, ctx, arena, info);
  if (!ClassElementQueueArray(e, ctx, arena, ref)) return false;
  info = ClassElementQueueInfo(ref);
  return true;
}

static bool ClassArraySource(const Expr* e, SimContext& ctx, Arena& arena,
                             ElementQueueSource& out) {
  ClassArrayRef ref;
  ArrayInfo info;
  if (!ClassQueueArrayOf(e, ctx, arena, ref, info)) return false;
  for (QueueObject* q : ClassElementQueues(ref, info, arena))
    out.queues.push_back(q);
  out.levels = QueueLevels(*out.queues.front());
  return true;
}

static bool ElementQueueSourceOf(const Expr* e, SimContext& ctx, Arena& arena,
                                 ElementQueueSource& out) {
  return FixedArraySource(e, ctx, arena, out) ||
         ClassArraySource(e, ctx, arena, out) ||
         QueueSource(e, ctx, arena, out);
}

static std::vector<QueueObject*> CopiesOf(const ElementQueueSource& src,
                                          const ElementQueueShape& shape,
                                          Arena& arena) {
  std::vector<QueueObject*> copies;
  copies.reserve(src.queues.size());
  for (const QueueObject* element : src.queues)
    copies.push_back(CopyElementQueue(element, shape, arena));
  return copies;
}

static bool FillQueueFromElementQueueSource(QueueObject* q, const Expr* rhs,
                                            SimContext& ctx, Arena& arena) {
  ElementQueueSource src;
  if (!ElementQueueSourceOf(rhs, ctx, arena, src)) return false;
  InstallElementCopies(q, CopiesOf(src, ShapeOf(*q), arena), arena);
  return true;
}

static bool AppendSpreadQueues(const Expr* item, const ElementQueueShape& shape,
                               SimContext& ctx, Arena& arena,
                               std::vector<QueueObject*>& copies) {
  ElementQueueSource src;
  if (!ElementQueueSourceOf(item, ctx, arena, src) ||
      src.levels != shape.levels)
    return false;
  for (QueueObject* copy : CopiesOf(src, shape, arena)) copies.push_back(copy);
  return true;
}

static std::vector<QueueObject*> ConcatElementCopies(
    const ElementQueueShape& shape, const Expr* rhs, SimContext& ctx,
    Arena& arena) {
  std::vector<QueueObject*> copies;
  for (const Expr* item : rhs->elements) {
    if (const QueueObject* element =
            ElementQueueOfSelect(item, ctx, arena, false)) {
      copies.push_back(CopyElementQueue(element, shape, arena));
      continue;
    }
    if (AppendSpreadQueues(item, shape, ctx, arena, copies)) continue;
    copies.push_back(FilledElementQueue(shape, item, ctx, arena));
  }
  return copies;
}

static bool FillQueueFromConcatenation(QueueObject* q, const Expr* rhs,
                                       SimContext& ctx, Arena& arena) {
  if (rhs->kind != ExprKind::kConcatenation) return false;
  InstallElementCopies(q, ConcatElementCopies(ShapeOf(*q), rhs, ctx, arena),
                       arena);
  return true;
}

std::vector<QueueObject*> ConcatElementQueues(const QueueObject& leaf,
                                              const Expr* rhs, SimContext& ctx,
                                              Arena& arena) {
  return ConcatElementCopies(ShapeAsElement(leaf), rhs, ctx, arena);
}

void BindElementQueueIterator(const QueueObject& outer, size_t pos,
                              std::string_view iter_name, SimContext& ctx,
                              Arena& arena) {
  const QueueObject* src = ElementQueueAt(outer, pos);
  if (src == nullptr) src = NewElementQueue(ShapeOf(outer), arena);
  QueueObject* item =
      ctx.CreateQueue(iter_name, outer.elem_width, -1, outer.is_4state);
  item->is_signed = outer.is_signed;
  item->element_kind = outer.element_kind;
  item->index_lo = src->index_lo;
  item->index_descending = src->index_descending;
  item->elements = src->elements;
  item->AllocateIdsForAppended();
}

bool FillQueueOfQueues(QueueObject* q, const Expr* pattern, SimContext& ctx,
                       Arena& arena) {
  if (!q->elements_are_queues) return false;
  if (FillQueueFromLocatorRows(q, pattern, ctx, arena)) return true;
  if (FillQueueFromElementQueueSource(q, pattern, ctx, arena)) return true;
  if (FillQueueFromConcatenation(q, pattern, ctx, arena)) return true;
  if (FillRowsFromFixedArray(q, pattern, ctx, arena)) return true;
  if (pattern->kind != ExprKind::kAssignmentPattern ||
      !pattern->pattern_keys.empty())
    return false;
  const std::vector<const Expr*> kItems =
      SpreadPatternItems(pattern, ctx, arena);
  std::vector<QueueObject*> rows;
  rows.reserve(kItems.size());
  for (const Expr* item : kItems)
    rows.push_back(ElementQueueFromItem(q, item, ctx, arena));
  InstallElementCopies(q, rows, arena);
  return true;
}

QueueObject* ElementQueueOfSelect(const Expr* sel, SimContext& ctx,
                                  Arena& arena, bool allocate) {
  if (sel->kind != ExprKind::kSelect || sel->index_end != nullptr) {
    return nullptr;
  }
  if (AssocArrayObject* aa = FindAssocArrayOfBase(sel->base, ctx, arena);
      aa != nullptr && aa->elements_are_queues) {
    return OfAssocElement(aa, sel, ctx, arena, allocate);
  }
  if (SelectsFixedElementQueue(sel, ctx))
    return OfFixedElement(sel, ctx, arena);
  if (QueueObject* q = ClassPropertyElementQueue(sel, ctx, arena)) return q;
  QueueObject* outer =
      allocate ? FindWrittenQueueOfBase(sel->base, ctx, arena, nullptr)
               : FindQueueOfBase(sel->base, ctx, arena);
  if (outer == nullptr || !outer->elements_are_queues) return nullptr;
  return OfQueueElement(outer, sel, ctx, arena);
}

const QueueObject* AssocElementQueueAt(const AssocArrayObject& aa,
                                       const Logic4Vec& key, Arena& arena) {
  const QueueObject* q = nullptr;
  if (aa.is_string_key) {
    auto it = aa.str_element_queues.find(AssocStringKey(key));
    if (it != aa.str_element_queues.end()) q = it->second;
  } else {
    auto it = aa.int_element_queues.find(
        AssocIntKey(key, aa.is_wildcard, aa.index_width, aa.is_index_signed));
    if (it != aa.int_element_queues.end()) q = it->second;
  }
  return q != nullptr ? q : NewElementQueue(ShapeOf(aa), arena);
}

bool SelectsElementQueue(const Expr* sel, SimContext& ctx, Arena& arena) {
  if (sel == nullptr || sel->kind != ExprKind::kSelect ||
      sel->base == nullptr || sel->index == nullptr ||
      sel->index_end != nullptr) {
    return false;
  }
  if (const AssocArrayObject* aa = FindAssocArrayOfBase(sel->base, ctx, arena))
    return aa->elements_are_queues;
  if (SelectsFixedElementQueue(sel, ctx) ||
      ClassPropertyElementQueue(sel, ctx, arena) != nullptr)
    return true;
  if (sel->base->kind == ExprKind::kIdentifier &&
      ctx.FindArrayInfo(sel->base->text) != nullptr)
    return false;
  const QueueObject* outer = FindQueueOfBase(sel->base, ctx, arena);
  return outer != nullptr && outer->elements_are_queues;
}

namespace {
struct ElementQueueSubarray {
  std::string prefix;
  ArrayInfo rest;
  bool valid = true;
};
}  // namespace

static bool ElementQueueSubarrayOf(const Expr* e, SimContext& ctx, Arena& arena,
                                   ElementQueueSubarray& out) {
  std::vector<const Expr*> indices;
  const Expr* root = e;
  for (; root->kind == ExprKind::kSelect; root = root->base) {
    if (root->index_end != nullptr) return false;
    indices.push_back(root->index);
  }
  if (root->kind != ExprKind::kIdentifier || indices.empty()) return false;
  const ArrayInfo* info = ctx.FindArrayInfo(root->text);
  if (info == nullptr || !info->elements_are_queues ||
      indices.size() >= info->dim_sizes.size())
    return false;
  out.prefix = std::string(root->text);
  for (auto it = indices.rbegin(); it != indices.rend(); ++it) {
    const Logic4Vec kIndex = EvalExpr(*it, ctx, arena);
    out.valid = out.valid && !HasUnknownBits(kIndex);
    out.prefix += "[" + std::to_string(kIndex.ToUint64()) + "]";
  }
  const auto kDepth = static_cast<std::ptrdiff_t>(indices.size());
  out.rest.dim_sizes.assign(info->dim_sizes.begin() + kDepth,
                            info->dim_sizes.end());
  out.rest.dim_los.assign(info->dim_los.begin() + kDepth, info->dim_los.end());
  out.rest.dim_descending.assign(info->dim_descending.begin() + kDepth,
                                 info->dim_descending.end());
  return true;
}

static uint32_t SubarrayElementCount(const ArrayInfo& rest) {
  uint32_t count = 1;
  for (uint32_t size : rest.dim_sizes) count *= size;
  return count;
}

static const QueueObject* SubarraySourceQueue(const ElementQueueSubarray& src,
                                              uint32_t k, SimContext& ctx) {
  return src.valid
             ? ctx.FindQueue(src.prefix + ArrayElementSuffixAt(src.rest, k))
             : nullptr;
}

bool TryElementQueueSubarrayAssign(const Stmt* stmt, SimContext& ctx,
                                   Arena& arena) {
  ElementQueueSubarray dst;
  ElementQueueSubarray src;
  if (!ElementQueueSubarrayOf(stmt->lhs, ctx, arena, dst) ||
      !ElementQueueSubarrayOf(stmt->rhs, ctx, arena, src))
    return false;
  const uint32_t kCount = SubarrayElementCount(dst.rest);
  for (uint32_t k = 0; dst.valid && k < kCount; ++k) {
    QueueObject* to =
        ctx.FindQueue(dst.prefix + ArrayElementSuffixAt(dst.rest, k));
    if (to == nullptr) return true;
    const QueueObject* from = SubarraySourceQueue(src, k, ctx);
    ReplaceQueueContents(
        to, from != nullptr ? *from : *NewElementQueue(ShapeOf(*to), arena),
        arena);
  }
  return true;
}

namespace {
struct ElementQueueTarget {
  std::string prefix;
  ArrayInfo info;
  ElementQueueLookup queue_at;
};
}  // namespace

static bool AssignElementQueueArray(const ElementQueueTarget& dst,
                                    const Expr* rhs, SimContext& ctx,
                                    Arena& arena) {
  if (rhs->kind == ExprKind::kAssignmentPattern) {
    AssignPatternToElementQueues(
        {.name = dst.prefix, .info = dst.info, .queue_at = dst.queue_at}, rhs,
        ctx, arena);
    return true;
  }
  if (rhs->kind == ExprKind::kConcatenation) {
    DistributeConcatToElementQueues(
        {.name = dst.prefix, .info = dst.info, .queue_at = dst.queue_at}, rhs,
        ctx, arena);
    return true;
  }
  ElementQueueSource src;
  if (!ElementQueueSourceOf(rhs, ctx, arena, src)) return false;
  const uint32_t kCount = ArrayElementCount(dst.info);
  if (src.queues.size() != kCount) {
    ctx.GetDiag().Error(rhs->range.start,
                        "array size mismatch in assignment to fixed-size array",
                        Subclause("7.6"));
    return true;
  }
  const std::vector<QueueObject*> kCopies =
      CopiesOf(src,
               ShapeAsElement(*dst.queue_at(dst.prefix +
                                            ArrayElementSuffixAt(dst.info, 0))),
               arena);
  for (uint32_t k = 0; k < kCount; ++k) {
    QueueObject* q =
        dst.queue_at(dst.prefix + ArrayElementSuffixAt(dst.info, k));
    ReplaceQueueContents(q, *kCopies[k], arena);
    ++q->generation;
  }
  return true;
}

static ElementQueueTarget ClassTarget(const ClassArrayRef& ref,
                                      const ArrayInfo& info, Arena& arena) {
  return {.prefix = ClassElementQueuePrefix(ref),
          .info = info,
          .queue_at = [ref, &arena](const std::string& name) {
            return ClassElementQueueNamed(ref, name, arena);
          }};
}

static bool ElementQueueTargetOf(const Expr* lhs, SimContext& ctx, Arena& arena,
                                 ElementQueueTarget& out) {
  if (FixedQueueArrayOf(lhs, ctx, arena, out.prefix, out.info)) {
    out.queue_at = [&ctx](const std::string& name) {
      return ctx.FindQueue(name);
    };
    return true;
  }
  ClassArrayRef ref;
  ArrayInfo info;
  if (!ClassQueueArrayOf(lhs, ctx, arena, ref, info)) return false;
  out = ClassTarget(ref, info, arena);
  return true;
}

bool InitClassElementQueues(const ClassArrayRef& ref, const Expr* init,
                            SimContext& ctx, Arena& arena) {
  if (ref.prop->element_queue == nullptr) return false;
  if (init != nullptr)
    AssignElementQueueArray(ClassTarget(ref, ClassElementQueueInfo(ref), arena),
                            init, ctx, arena);
  return true;
}

static bool NamesModuleArrays(const Stmt* stmt, SimContext& ctx) {
  return stmt->lhs->kind == ExprKind::kIdentifier &&
         stmt->rhs->kind == ExprKind::kIdentifier &&
         ctx.FindArrayInfo(stmt->lhs->text) != nullptr &&
         (ctx.FindArrayInfo(stmt->rhs->text) != nullptr ||
          ctx.FindQueue(stmt->rhs->text) != nullptr);
}

bool TryElementQueueArrayAssign(const Stmt* stmt, SimContext& ctx,
                                Arena& arena) {
  if (NamesModuleArrays(stmt, ctx)) return false;
  ElementQueueTarget dst;
  return ElementQueueTargetOf(stmt->lhs, ctx, arena, dst) &&
         AssignElementQueueArray(dst, stmt->rhs, ctx, arena);
}

QueueObject* ElementQueueAtPos(QueueObject* outer, size_t pos, Arena& arena) {
  QueueObject*& q = outer->element_queues[outer->ElementQueueKeyAt(pos)];
  if (q == nullptr) q = NewElementQueue(ShapeOf(*outer), arena);
  return q;
}

QueueObject* DefaultElementQueue(const QueueObject& outer, Arena& arena) {
  return NewElementQueue(ShapeOf(outer), arena);
}

bool TryCopyElementQueueToArray(const Stmt* stmt, const ArrayInfo& dst,
                                SimContext& ctx, Arena& arena) {
  const QueueObject* src = ElementQueueOfSelect(stmt->rhs, ctx, arena, false);
  if (src == nullptr || dst.is_dynamic || dst.is_queue) return false;
  std::vector<Logic4Vec> leaves;
  CollectElementQueueLeaves(*src, arena, leaves);
  const uint32_t kCount = ArrayElementCount(dst);
  if (leaves.size() != kCount) {
    ctx.GetDiag().Error(stmt->range.start,
                        "array size mismatch in assignment to fixed-size array",
                        Subclause("7.6"));
    return true;
  }
  for (uint32_t k = 0; k < kCount; ++k) {
    Variable* element = ctx.FindVariable(std::string(stmt->lhs->text) +
                                         ArrayElementSuffixAt(dst, k));
    if (element == nullptr) continue;
    element->value = OwnRhsWords(leaves[k], arena);
    element->NotifyWatchers();
  }
  return true;
}

}  // namespace delta
