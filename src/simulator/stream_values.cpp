#include "simulator/stream_values.h"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/class_object.h"
#include "simulator/element_queue_rows.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_struct_property.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/stream_members.h"
#include "simulator/variable.h"

namespace delta {

static constexpr uint32_t kHandleWidth = 64;

static const Expr* WithoutElementSelects(const Expr* expr) {
  while (expr->kind == ExprKind::kSelect && expr->base != nullptr)
    expr = expr->base;
  return expr;
}

static bool NamesAValueLocal(const Expr* expr, SimContext& ctx) {
  return expr->kind == ExprKind::kIdentifier && !NamesTheRunningObject(expr) &&
         ctx.FindLocalVariable(expr->text) != nullptr &&
         ctx.GetVariableClassType(expr->text).empty();
}

static std::optional<StreamedKind> KindOfOwnMember(const Expr* name,
                                                   SimContext& ctx) {
  ClassObject* self = ctx.CurrentThis();
  if (name->kind != ExprKind::kIdentifier || self == nullptr)
    return std::nullopt;
  const ClassTypeInfo* level = BareNamePropertyClass(name, ctx);
  const ClassTypeInfo::PropertyInfo* prop =
      level != nullptr ? level->FindProperty(name->text) : nullptr;
  if (prop == nullptr) return std::nullopt;
  return KindOfMember({.obj = *self, .level = *level, .prop = *prop}, ctx);
}

static const StructTypeInfo* LayoutOfItem(const Expr* expr, SimContext& ctx) {
  const Expr* root = WithoutElementSelects(expr);
  if (root->kind == ExprKind::kCall)
    return UnpackedLayout(CallResultStructLayout(root, ctx, ctx.GetArena()));
  if (const StructTypeInfo* layout = StructLayoutOfOperand(root, ctx))
    return UnpackedLayout(layout);
  const std::optional<StreamedKind> kOwn = KindOfOwnMember(root, ctx);
  return kOwn ? kOwn->layout : nullptr;
}

static bool NamesAStructuresHandle(const Expr* expr, SimContext& ctx) {
  const Expr* root = WithoutElementSelects(expr);
  if (root->kind != ExprKind::kMemberAccess || root->lhs == nullptr ||
      root->rhs == nullptr || root->rhs->kind != ExprKind::kIdentifier) {
    return false;
  }
  const StructTypeInfo* holder = LayoutOfItem(root->lhs, ctx);
  const StructFieldInfo* field =
      holder != nullptr ? FindStructField(holder, root->rhs->text) : nullptr;
  return field != nullptr && StructMemberClass(*field, ctx) != nullptr;
}

static bool NamesHandles(const Expr* expr, SimContext& ctx) {
  if (expr->kind == ExprKind::kTernary)
    return NamesHandles(expr->true_expr, ctx) ||
           NamesHandles(expr->false_expr, ctx);
  if (NamesAValueLocal(expr, ctx)) return false;
  return DeclaredClassOfHandle(expr, ctx) != nullptr ||
         NamesAStructuresHandle(expr, ctx);
}

StreamedKind StreamedKindOf(const Expr* expr, SimContext& ctx) {
  if (NamesHandles(expr, ctx))
    return {.handles = true, .layout = nullptr, .skipped = false};
  return {
      .handles = false, .layout = LayoutOfItem(expr, ctx), .skipped = false};
}

static Logic4Vec ElementNamed(const std::string& name, const ArrayInfo& info,
                              SimContext& ctx) {
  const Variable* var = ctx.FindVariable(name);
  return var != nullptr ? var->value
                        : MakeLogic4Vec(ctx.GetArena(), info.elem_width);
}

static std::vector<Logic4Vec> ArrayValues(std::string_view name,
                                          const ArrayInfo& info,
                                          SimContext& ctx) {
  std::vector<Logic4Vec> values;
  const uint32_t kCount = ArrayElementCount(info);
  for (uint32_t k = 0; k < kCount; ++k) {
    const std::string kElement =
        std::string(name) + ArrayElementSuffixAt(info, k);
    if (const QueueObject* queue = ctx.FindQueue(kElement)) {
      CollectElementQueueLeaves(*queue, ctx.GetArena(), values);
    } else {
      values.push_back(ElementNamed(kElement, info, ctx));
    }
  }
  return values;
}

static std::vector<Logic4Vec> ArraySliceValues(const Expr* elem,
                                               const ArrayInfo& info,
                                               SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const StreamSliceRange kItems =
      ResolveWithRange(elem->stream_range, ctx, arena, GeomOfArray(info));
  const Logic4Vec kNonexistent =
      info.is_4state ? MakeAllX(arena, info.elem_width)
                     : MakeLogic4VecVal(arena, info.elem_width, 0);
  std::vector<Logic4Vec> values;
  for (uint32_t i = 0; i < kItems.count; ++i) {
    const int64_t kOffset = kItems.ItemFromLeft(i, info.is_descending);
    const bool kExists = kOffset >= 0 && kOffset < int64_t{info.size};
    const uint32_t kIndex = info.lo + static_cast<uint32_t>(kOffset);
    values.push_back(kExists ? ElementNamed(std::string(elem->text) + "[" +
                                                std::to_string(kIndex) + "]",
                                            info, ctx)
                             : kNonexistent);
  }
  return values;
}

static std::vector<Logic4Vec> QueueValues(const Expr* elem,
                                          const QueueObject& queue,
                                          SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  std::vector<Logic4Vec> values;
  if (elem->stream_range == nullptr) {
    CollectElementQueueLeaves(queue, arena, values);
    return values;
  }
  const StreamSliceRange kItems =
      ResolveWithRange(elem->stream_range, ctx, arena, GeomOfQueue(queue));
  for (uint32_t i = 0; i < kItems.count; ++i) {
    const int64_t kPos = kItems.ItemFromLeft(i, false);
    const bool kExists =
        kPos >= 0 && kPos < static_cast<int64_t>(queue.elements.size());
    values.push_back(kExists ? queue.elements[static_cast<size_t>(kPos)]
                             : NonexistentQueueElement(&queue, arena));
  }
  return values;
}

static std::vector<Logic4Vec> PropertySliceValues(const Expr* elem,
                                                  const ClassArrayRef& ref,
                                                  SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const StreamSliceRange kItems = ResolveWithRange(
      elem->stream_range, ctx, arena,
      {.size = ref.size, .lo = ref.lo, .varies = ref.prop->is_dynamic});
  const bool kDescends = ClassArrayDimensionDescends(ref);
  std::vector<Logic4Vec> values;
  values.reserve(kItems.count);
  for (uint32_t i = 0; i < kItems.count; ++i) {
    values.push_back(ReadClassArrayElement(
        ref, ref.lo + kItems.ItemFromLeft(i, kDescends), ctx, arena));
  }
  return values;
}

static std::optional<std::vector<Logic4Vec>> MemberSliceValues(
    const Expr* elem, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  size_t depth = 0;
  const StructFieldInfo* field = MemberArrayOperand(elem, ctx, depth);
  std::vector<Logic4Vec> leaves;
  if (field == nullptr || !CollectMemberArrayLeaves(elem, ctx, arena, leaves))
    return std::nullopt;
  const PackedRange& dim = field->elem_dims[depth];
  const auto kSize = static_cast<int64_t>(leaves.size());
  const StreamSliceRange kItems =
      ResolveWithRange(elem->stream_range, ctx, arena,
                       {.size = static_cast<uint32_t>(kSize),
                        .lo = dim.LowIndex(),
                        .varies = false});
  const Logic4Vec kNonexistent =
      MemberIsTwoState(*field, ctx)
          ? MakeLogic4VecVal(arena, leaves.front().width, 0)
          : MakeAllX(arena, leaves.front().width);
  const bool kDescends = dim.left > dim.right;
  std::vector<Logic4Vec> values;
  for (uint32_t i = 0; i < kItems.count; ++i) {
    const int64_t kOffset = kItems.ItemFromLeft(i, kDescends);
    const int64_t kPos = kDescends ? kSize - 1 - kOffset : kOffset;
    values.push_back(kPos >= 0 && kPos < kSize
                         ? leaves[static_cast<size_t>(kPos)]
                         : kNonexistent);
  }
  return values;
}

static std::optional<std::vector<Logic4Vec>> NamedAggregateValues(
    const Expr* elem, SimContext& ctx) {
  if (const ArrayInfo* info = ctx.FindArrayInfo(elem->text);
      info != nullptr && !info->is_dynamic) {
    return elem->stream_range != nullptr ? ArraySliceValues(elem, *info, ctx)
                                         : ArrayValues(elem->text, *info, ctx);
  }
  if (const QueueObject* queue = ctx.FindQueue(elem->text))
    return QueueValues(elem, *queue, ctx);
  if (const AssocArrayObject* aa = ctx.FindAssocArray(elem->text)) {
    std::vector<Logic4Vec> values;
    CollectAssocValues(*aa, ctx.GetArena(), values);
    return values;
  }
  return std::nullopt;
}

static std::optional<std::vector<Logic4Vec>> PropertyArrayValues(
    const Expr* elem, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  ClassArrayRef ref;
  if (elem->stream_range != nullptr) {
    if (ResolveClassArray(elem, ctx, arena, ref))
      return PropertySliceValues(elem, ref, ctx);
    std::optional<std::vector<Logic4Vec>> items = MemberSliceValues(elem, ctx);
    if (items) return items;
  }
  if (const QueueObject* queue = FindQueueOfBase(elem, ctx, arena))
    return QueueValues(elem, *queue, ctx);
  std::vector<Logic4Vec> values;
  if (const AssocArrayObject* aa = FindAssocArrayOfBase(elem, ctx, arena)) {
    CollectAssocValues(*aa, arena, values);
    return values;
  }
  if (!PropertyArrayElements(elem, ctx, arena, values)) return std::nullopt;
  return values;
}

std::optional<std::vector<Logic4Vec>> AggregateValues(const Expr* elem,
                                                      SimContext& ctx) {
  if (elem->kind == ExprKind::kIdentifier) {
    std::optional<std::vector<Logic4Vec>> values =
        NamedAggregateValues(elem, ctx);
    if (values) return values;
  }
  if (elem->kind != ExprKind::kIdentifier &&
      elem->kind != ExprKind::kMemberAccess && elem->kind != ExprKind::kSelect)
    return std::nullopt;
  return PropertyArrayValues(elem, ctx);
}

static std::vector<Logic4Vec> SplitByWidth(const Logic4Vec& value,
                                           uint32_t width, Arena& arena) {
  if (width == 0 || value.width <= width || value.width % width != 0)
    return {value};
  std::vector<Logic4Vec> parts;
  for (uint32_t at = value.width; at > 0; at -= width)
    parts.push_back(ExtractBitField(arena, value, at - width, width));
  return parts;
}

std::vector<Logic4Vec> StreamedValues(const Expr* elem,
                                      const StreamedKind& kind,
                                      SimContext& ctx) {
  std::optional<std::vector<Logic4Vec>> values = AggregateValues(elem, ctx);
  if (values) return *values;
  const Logic4Vec kValue = EvalExpr(elem, ctx, ctx.GetArena());
  if (kind.handles) return SplitByWidth(kValue, kHandleWidth, ctx.GetArena());
  if (kind.layout != nullptr)
    return SplitByWidth(kValue, kind.layout->total_width, ctx.GetArena());
  return {kValue};
}

static std::optional<ArrayGeom> FixedArrayGeom(const Expr* elem,
                                               SimContext& ctx) {
  if (elem->kind == ExprKind::kIdentifier) {
    const ArrayInfo* info = ctx.FindArrayInfo(elem->text);
    if (info != nullptr && !info->is_dynamic) return GeomOfArray(*info);
  }
  ClassArrayRef ref;
  if (ResolveClassArray(elem, ctx, ctx.GetArena(), ref)) {
    if (ref.prop->is_dynamic) return std::nullopt;
    return ArrayGeom{.size = ref.size, .lo = ref.lo, .varies = false};
  }
  size_t depth = 0;
  const StructFieldInfo* field = MemberArrayOperand(elem, ctx, depth);
  if (field == nullptr) return std::nullopt;
  const PackedRange& dim = field->elem_dims[depth];
  return ArrayGeom{
      .size = static_cast<uint32_t>(dim.HighIndex() - dim.LowIndex() + 1),
      .lo = dim.LowIndex(),
      .varies = false};
}

bool WithRangeLeavesArray(const Expr* elem, SimContext& ctx) {
  if (elem->stream_range == nullptr) return false;
  const std::optional<ArrayGeom> kGeom = FixedArrayGeom(elem, ctx);
  if (!kGeom) return false;
  const StreamSliceRange kItems =
      ResolveWithRange(elem->stream_range, ctx, ctx.GetArena(), *kGeom);
  return kItems.count > 0 &&
         (kItems.start < 0 || kItems.start + kItems.count > kGeom->size);
}

}  // namespace delta
