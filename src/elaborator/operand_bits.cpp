#include "elaborator/operand_bits.h"

#include <algorithm>
#include <cstdint>
#include <optional>

#include "common/packed_range.h"
#include "elaborator/const_eval.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/storage_shape.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"

namespace delta {

static std::optional<StorageStep> StepOfSelect(const Expr& select,
                                               const ScopeMap& constants) {
  const std::optional<int64_t> kIndex = ConstEvalInt(select.index, constants);
  const std::optional<int64_t> kEnd =
      select.index_end != nullptr ? ConstEvalInt(select.index_end, constants)
                                  : kIndex;
  if (!kIndex || !kEnd) return std::nullopt;
  const PartSelectIndices kTarget = PartSelectTargetIndices(
      *kIndex, *kEnd, select.is_part_select_plus, select.is_part_select_minus);
  return StorageStep{.member = {},
                     .lo = std::min(kTarget.first, kTarget.second),
                     .hi = std::max(kTarget.first, kTarget.second)};
}

const Expr* RootOfOperand(const Expr* operand) {
  while (operand->kind == ExprKind::kSelect ||
         operand->kind == ExprKind::kMemberAccess) {
    operand = operand->kind == ExprKind::kSelect ? operand->base : operand->lhs;
  }
  return operand;
}

std::optional<StoragePath> PathOfOperand(const Expr* operand,
                                         const ScopeMap& constants) {
  StoragePath path;
  for (const Expr* root = RootOfOperand(operand); operand != root;) {
    if (operand->kind == ExprKind::kMemberAccess) {
      path.push_back({.member = operand->rhs->text});
      operand = operand->lhs;
      continue;
    }
    const std::optional<StorageStep> kStep = StepOfSelect(*operand, constants);
    if (!kStep) return std::nullopt;
    path.push_back(*kStep);
    operand = operand->base;
  }
  std::ranges::reverse(path);
  return path;
}

std::optional<OperandBits> BitsOfOperand(const Expr* operand,
                                         const ExprTypeScope& types) {
  const std::optional<StoragePath> kPath =
      PathOfOperand(operand, types.constants);
  if (!kPath) return std::nullopt;
  const std::optional<UnpackedArrayType> kWhole =
      ExprSelfArrayType(RootOfOperand(operand), types);
  if (!kWhole) return std::nullopt;
  return BitsAt(*kPath, StorageOf(*kWhole, {.tables = *types.array_tables,
                                            .constants = types.constants,
                                            .arena = types.arena}));
}

}  // namespace delta
