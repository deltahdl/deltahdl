#include "elaborator/operand_bits.h"

#include <cstdint>
#include <optional>
#include <ranges>
#include <string_view>
#include <utility>

#include "common/packed_range.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/net_data_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

uint64_t CountOf(const PackedRange& range) {
  return static_cast<uint64_t>(range.HighIndex() - range.LowIndex() + 1);
}

std::optional<PackedRange> RangeOfDim(const Expr* dim,
                                      const ExprTypeScope& types) {
  if (dim == nullptr) return std::nullopt;
  const std::optional<FixedRange> kBounds = FixedBounds(dim, types.constants);
  if (!kBounds) return std::nullopt;
  return PackedRange{kBounds->first, kBounds->second};
}

std::optional<uint64_t> WidthOf(const UnpackedArrayType& value,
                                const ExprTypeScope& types) {
  uint64_t width =
      EvalTypeWidth(value.element, types.typedefs, types.constants);
  for (const Expr* dim : value.dims) {
    const std::optional<PackedRange> kRange = RangeOfDim(dim, types);
    if (!kRange) return std::nullopt;
    width *= CountOf(*kRange);
  }
  return width;
}

std::optional<UnpackedArrayType> ValueOfOperand(const Expr* operand,
                                                const ExprTypeScope& types) {
  std::optional<UnpackedArrayType> value = ExprSelfArrayType(operand, types);
  if (!value) return std::nullopt;
  return WithTypedefDims(value->element, std::move(value->dims),
                         *types.array_tables);
}

std::optional<OperandBits> MemberBits(const UnpackedArrayType& holder,
                                      std::string_view name,
                                      const ExprTypeScope& types) {
  const DataType* aggregate = ResolvedAggregateType(
      holder.element, types.typedefs, types.constants, types.arena);
  if (aggregate == nullptr) return std::nullopt;
  uint64_t low = 0;
  for (const StructMember& member :
       aggregate->struct_members | std::views::reverse) {
    const std::optional<uint64_t> kWidth =
        WidthOf({MemberWrittenType(member), member.unpacked_dims}, types);
    if (!kWidth) return std::nullopt;
    if (member.name == name) return OperandBits{low, *kWidth};
    if (aggregate->kind == DataTypeKind::kStruct) low += *kWidth;
  }
  return std::nullopt;
}

std::optional<PackedRange> SelectedRange(const UnpackedArrayType& holder,
                                         uint64_t width,
                                         const ExprTypeScope& types) {
  if (!holder.dims.empty()) return RangeOfDim(holder.dims.front(), types);
  const DataType* array = PackedArrayType(holder.element, types.typedefs);
  if (array == nullptr)
    return PackedRange::Implicit(static_cast<uint32_t>(width));
  const auto [kLeft, kRight] = PackedRangesOf(*array, types.constants).front();
  if (!kLeft || !kRight) return std::nullopt;
  return PackedRange{*kLeft, *kRight};
}

std::optional<OperandBits> SelectBits(const Expr* select,
                                      const PackedRange& range, uint64_t width,
                                      const ScopeMap& constants) {
  const std::optional<int64_t> kIndex = ConstEvalInt(select->index, constants);
  const std::optional<int64_t> kEnd =
      select->index_end != nullptr ? ConstEvalInt(select->index_end, constants)
                                   : kIndex;
  if (!kIndex || !kEnd) return std::nullopt;
  const PartSelectIndices kTarget =
      PartSelectTargetIndices(*kIndex, *kEnd, select->is_part_select_plus,
                              select->is_part_select_minus);
  const PartSelectBits kElements =
      PartSelectStorageBits(range, kTarget.first, kTarget.second);
  const uint64_t kStride = width / CountOf(range);
  return OperandBits{kElements.lo * kStride, kElements.width * kStride};
}

}  // namespace

const Expr* RootOfOperand(const Expr* operand) {
  while (operand->kind == ExprKind::kSelect ||
         operand->kind == ExprKind::kMemberAccess) {
    operand = operand->kind == ExprKind::kSelect ? operand->base : operand->lhs;
  }
  return operand;
}

std::optional<OperandBits> BitsOfOperand(const Expr* operand,
                                         const ExprTypeScope& types) {
  if (operand->kind == ExprKind::kIdentifier) {
    const std::optional<UnpackedArrayType> kWhole =
        ValueOfOperand(operand, types);
    if (!kWhole) return std::nullopt;
    const std::optional<uint64_t> kWidth = WidthOf(*kWhole, types);
    if (!kWidth) return std::nullopt;
    return OperandBits{0, *kWidth};
  }
  const bool kIsMember = operand->kind == ExprKind::kMemberAccess;
  const Expr* outer = kIsMember ? operand->lhs : operand->base;
  const std::optional<UnpackedArrayType> kHolder = ValueOfOperand(outer, types);
  if (!kHolder) return std::nullopt;
  const std::optional<OperandBits> kOuter = BitsOfOperand(outer, types);
  if (!kOuter) return std::nullopt;
  std::optional<OperandBits> part;
  if (kIsMember) {
    part = MemberBits(*kHolder, operand->rhs->text, types);
  } else if (const std::optional<PackedRange> kRange =
                 SelectedRange(*kHolder, kOuter->width, types)) {
    part = SelectBits(operand, *kRange, kOuter->width, types.constants);
  }
  if (!part) return std::nullopt;
  return OperandBits{kOuter->low + part->low, part->width};
}

}  // namespace delta
