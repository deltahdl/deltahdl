#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/element_queue_rows.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

static void FillElementsLeftToRight(
    const Stmt* stmt, const ArrayInfo& dst, SimContext& ctx,
    const std::function<Logic4Vec(uint32_t)>& value_of) {
  for (uint32_t i = 0; i < dst.size; ++i) {
    uint32_t di =
        dst.is_descending ? (dst.lo + dst.size - 1 - i) : (dst.lo + i);
    auto name = std::string(stmt->lhs->text) + "[" + std::to_string(di) + "]";
    auto* elem = ctx.FindVariable(name);
    if (!elem) continue;
    elem->value = value_of(i);
    elem->NotifyWatchers();
  }
}

static bool TryStringLiteralToArray(const Stmt* stmt, const ArrayInfo& dst,
                                    SimContext& ctx, Arena& arena) {
  const Expr* str = StringLiteralSource(stmt->rhs);
  if (str == nullptr) return false;
  Logic4Vec packed = EvalExpr(str, ctx, arena);
  FillElementsLeftToRight(stmt, dst, ctx, [&](uint32_t i) {
    return MakeLogic4VecVal(arena, dst.elem_width,
                            StringLiteralByteAt(packed, i));
  });
  return true;
}

bool TryFillArrayFromMember(const Stmt* stmt, const ArrayInfo& dst,
                            SimContext& ctx, Arena& arena) {
  std::vector<Logic4Vec> leaves;
  if (!CollectMemberArrayLeaves(stmt->rhs, ctx, arena, leaves)) return false;
  const auto kCount = std::min<size_t>(leaves.size(), ArrayElementCount(dst));
  for (uint32_t k = 0; k < kCount; ++k) {
    Variable* elem = ctx.FindVariable(std::string(stmt->lhs->text) +
                                      ArrayElementSuffixAt(dst, k));
    elem->value = ResizeToWidth(leaves[k], dst.elem_width, arena);
    elem->NotifyWatchers();
  }
  return true;
}

static bool NamesArraySource(const Expr* e) {
  return e->kind == ExprKind::kIdentifier ||
         e->kind == ExprKind::kMemberAccess || e->kind == ExprKind::kSelect;
}

static const QueueObject* SourceQueue(const Expr* rhs, SimContext& ctx,
                                      Arena& arena) {
  if (rhs->kind == ExprKind::kSelect)
    return ElementQueueOfSelect(rhs, ctx, arena, false);
  return FindQueueOfBase(rhs, ctx, arena);
}

static void CollectArraySourceLeaves(const Expr* rhs, SimContext& ctx,
                                     Arena& arena,
                                     std::vector<Logic4Vec>& out) {
  if (const QueueObject* q = SourceQueue(rhs, ctx, arena)) {
    CollectElementQueueLeaves(*q, arena, out);
    return;
  }
  const std::string_view kKey = rhs->kind == ExprKind::kIdentifier
                                    ? ArrayRootKey(rhs, arena)
                                    : std::string_view();
  const ArrayInfo* info = ctx.FindArrayInfo(kKey);
  if (info == nullptr || info->is_dynamic || info->is_queue) {
    CollectQueueElements(rhs, ctx, arena, out);
    return;
  }
  CollectArrayLeaves(kKey, *info, ctx, out);
}

bool PackMemberArraySource(const Stmt* stmt, SimContext& ctx, Arena& arena,
                           std::optional<Logic4Vec>& bits) {
  size_t depth = 0;
  const StructFieldInfo* field = MemberArrayOperand(stmt->lhs, ctx, depth);
  if (field == nullptr || !NamesArraySource(stmt->rhs)) return false;
  std::vector<Logic4Vec> leaves;
  CollectArraySourceLeaves(stmt->rhs, ctx, arena, leaves);
  const uint32_t kLeaves = MemberLeafCount(*field, depth);
  if (leaves.size() != kLeaves) {
    ctx.GetDiag().Error(stmt->range.start,
                        "array size mismatch in assignment to fixed-size array",
                        Subclause("7.6"));
    bits.reset();
    return true;
  }
  const uint32_t kWidth = field->width / MemberLeafCount(*field, 0);
  bits = MakeLogic4VecVal(arena, kWidth * kLeaves, 0);
  for (uint32_t k = 0; k < kLeaves; ++k) {
    DepositBitField(*bits, (kLeaves - 1 - k) * kWidth,
                    MemberStoreBits(leaves[k], field->type_kind, kWidth, arena),
                    kWidth);
  }
  return true;
}

bool TryFillArrayFromValue(const Stmt* stmt, const ArrayInfo& dst,
                           SimContext& ctx, Arena& arena) {
  if (dst.is_dynamic || dst.is_queue || dst.dim_sizes.size() > 1) return false;
  return TryStringLiteralToArray(stmt, dst, ctx, arena);
}

}  // namespace delta
