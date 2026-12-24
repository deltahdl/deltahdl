#include "simulator/select_width.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>

#include "common/arena.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

static size_t SelectCount(const Expr* sel) {
  size_t count = 0;
  for (; sel->kind == ExprKind::kSelect; sel = sel->base) ++count;
  return count;
}

static const Expr* SelectedRoot(const Expr* sel) {
  while (sel->kind == ExprKind::kSelect) sel = sel->base;
  return sel;
}

static uint32_t PartSelectCount(const Expr* sel, SimContext& ctx,
                                Arena& arena) {
  const bool kIndexed = sel->is_part_select_plus || sel->is_part_select_minus;
  const Logic4Vec kEnd = EvalExpr(sel->index_end, ctx, arena);
  if (HasUnknownBits(kEnd)) return 0;
  int64_t start = 0;
  if (!kIndexed) {
    const Logic4Vec kStart = EvalExpr(sel->index, ctx, arena);
    if (HasUnknownBits(kStart)) return 0;
    start = SelectBoundValue(kStart);
  }
  const PartSelectIndices kTarget = PartSelectTargetIndices(
      start, SelectBoundValue(kEnd), sel->is_part_select_plus,
      sel->is_part_select_minus);
  if (kTarget.declared_width == 0) return 0;
  return static_cast<uint32_t>(std::max(kTarget.first, kTarget.second) -
                               std::min(kTarget.first, kTarget.second) + 1);
}

static uint32_t WidthAfter(const SelectedShape& shape, size_t packed_selects) {
  if (packed_selects > shape.packed.size()) return shape.is_string ? 8 : 1;
  uint32_t width = shape.width;
  for (size_t i = 0; i < packed_selects; ++i) {
    const PackedRange& dim = shape.packed[i];
    width /= static_cast<uint32_t>(dim.HighIndex() - dim.LowIndex() + 1);
  }
  return width;
}

static uint32_t SelectWidthIn(const SelectedShape& shape, const Expr* sel,
                              SimContext& ctx, Arena& arena) {
  const size_t kSelects = SelectCount(sel);
  const bool kRange = sel->index_end != nullptr;
  if (kSelects < shape.unpacked + (kRange ? 1 : 0)) return 0;
  const uint32_t kWidth = WidthAfter(shape, kSelects - shape.unpacked);
  return kRange ? kWidth * PartSelectCount(sel, ctx, arena) : kWidth;
}

static SelectedShape ShapeOfVariable(const Variable& var, size_t unpacked) {
  SelectedShape shape{.width = var.value.width,
                      .unpacked = unpacked,
                      .packed = {},
                      .is_string = var.is_string};
  if (var.is_string) return shape;
  shape.packed.push_back(var.DeclaredRange());
  shape.packed.insert(shape.packed.end(), var.inner_packed_dims.begin(),
                      var.inner_packed_dims.end());
  return shape;
}

static size_t ArrayDimCount(const ArrayInfo& array) {
  return std::max<size_t>(array.dim_sizes.size(), 1);
}

static size_t QueueDimCount(const QueueObject& q) {
  return q.elements_are_queues ? q.nested_queue_levels + 2 : 1;
}

static size_t AssocDimCount(const AssocArrayObject& aa) {
  if (aa.element_assoc != nullptr) return 1 + AssocDimCount(*aa.element_assoc);
  return aa.elements_are_queues ? aa.nested_queue_levels + 2 : 1;
}

static std::optional<size_t> UnpackedDimsNamed(std::string_view name,
                                               SimContext& ctx) {
  if (const QueueObject* q = ctx.FindQueue(name)) return QueueDimCount(*q);
  if (const AssocArrayObject* aa = ctx.FindAssocArray(name))
    return AssocDimCount(*aa);
  const ArrayInfo* array = ctx.FindArrayInfo(name);
  if (array == nullptr) return 0;
  if (array->elem_type_is_unpacked_array) return std::nullopt;
  return ArrayDimCount(*array) + array->element_dims;
}

static std::optional<SelectedShape> StructMemberShape(const Expr* root,
                                                      SimContext& ctx) {
  const StructFieldInfo* field = ResolveStructMember(root, ctx);
  if (field == nullptr) return std::nullopt;
  SelectedShape shape{.width = field->width / MemberLeafCount(*field, 0),
                      .unpacked = field->elem_dims.size(),
                      .packed = field->packed_dims,
                      .is_string = field->type_kind == DataTypeKind::kString};
  if (field->is_dynamic || field->is_assoc) {
    shape.width = field->dyn_elem_width;
    shape.unpacked = 1;
  }
  if (IsRealMemberKind(field->type_kind)) shape.width = 0;
  return shape;
}

uint32_t SelectExprWidth(const Variable& var, const Expr* sel, SimContext& ctx,
                         Arena& arena) {
  const size_t kWithin = SelectDepthWithin(var, sel, ctx, arena) + 1;
  return SelectWidthIn(ShapeOfVariable(var, SelectCount(sel) - kWithin), sel,
                       ctx, arena);
}

uint32_t DeclaredSelectWidth(const Expr* sel, SimContext& ctx, Arena& arena) {
  const Expr* root = SelectedRoot(sel);
  const std::string_view kName = ArrayRootKey(root, arena);
  if (const Variable* var = ResolveLhsVariable(sel, ctx)) {
    const std::optional<size_t> kUnpacked = UnpackedDimsNamed(kName, ctx);
    return kUnpacked ? SelectWidthIn(ShapeOfVariable(*var, *kUnpacked), sel,
                                     ctx, arena)
                     : var->value.width;
  }
  if (auto shape = ClassPropertyShape(root, ctx))
    return SelectWidthIn(*shape, sel, ctx, arena);
  if (auto shape = StructMemberShape(root, ctx))
    return SelectWidthIn(*shape, sel, ctx, arena);
  const ArrayInfo* array = ctx.FindArrayInfo(kName);
  if (array == nullptr) return 0;
  return SelectWidthIn(
      {.width = array->elem_width,
       .unpacked = ArrayDimCount(*array),
       .packed = {},
       .is_string = array->elem_type_kind == DataTypeKind::kString},
      sel, ctx, arena);
}

}  // namespace delta
