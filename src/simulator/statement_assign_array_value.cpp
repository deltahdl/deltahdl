#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/element_queue_rows.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/evaluation_internal.h"
#include "simulator/pattern_type_key.h"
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
    StoreArrayElement(elem, value_of(i), ctx.GetArena());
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
    StoreArrayElement(elem, leaves[k], arena);
  }
  return true;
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
  if (info == nullptr) {
    CollectQueueElements(rhs, ctx, arena, out);
    return;
  }
  CollectArrayLeaves(kKey, *info, ctx, out);
}

namespace {

constexpr std::string_view kMemberScratch = "$member";

struct ArrayValueLeaves {
  std::vector<Logic4Vec> values = {};
  bool refused = false;
};

void TypeMemberElement(const StructFieldInfo& field, SimContext& ctx,
                       Variable& elem) {
  elem.is_4state = !NonexistentMemberIsZero(field, ctx);
  elem.is_signed = field.is_signed;
  elem.is_string = field.type_kind == DataTypeKind::kString;
  elem.is_real = IsRealMemberKind(field.type_kind);
}

void CreateMemberScratch(const StructFieldInfo& field, const ArrayInfo& shape,
                         const std::shared_ptr<bool>& written, SimContext& ctx,
                         Arena& arena) {
  ctx.RegisterLocalArray(kMemberScratch, shape);
  ctx.RecordLocalLayout(kMemberScratch, field.nested);
  for (uint32_t k = 0; k < ArrayElementCount(shape); ++k) {
    Variable* elem = ctx.CreateLocalVariable(
        *arena.Create<std::string>(std::string(kMemberScratch) +
                                   ArrayElementSuffixAt(shape, k)),
        shape.elem_width);
    TypeMemberElement(field, ctx, *elem);
    elem->AddWatcher([written]() {
      *written = true;
      return true;
    });
  }
}

ArrayValueLeaves BuiltLeaves(const MemberArrayValue& v, const Expr* built,
                             SimContext& ctx, Arena& arena) {
  ArrayInfo shape = MemberArrayShape(v.field, v.depth);
  TakeElementType(v.field, shape);
  shape.is_4state = !NonexistentMemberIsZero(v.field, ctx);
  const auto kWritten = std::make_shared<bool>(false);
  ArrayValueLeaves leaves;
  ctx.PushScope();
  CreateMemberScratch(v.field, shape, kWritten, ctx, arena);
  if (built->kind == ExprKind::kConcatenation) {
    DistributeConcatToArray(kMemberScratch, shape, built, ctx, arena);
  } else {
    DistributePatternToArray(kMemberScratch, shape, built, ctx, arena);
  }
  leaves.refused = !*kWritten;
  if (*kWritten) CollectArrayLeaves(kMemberScratch, shape, ctx, leaves.values);
  ctx.PopScope();
  return leaves;
}

ArrayValueLeaves LiteralLeaves(const MemberArrayValue& v, const Expr* literal,
                               SimContext& ctx, Arena& arena) {
  constexpr uint32_t kCharBits = 8;
  const Logic4Vec kPacked = EvalExpr(literal, ctx, arena);
  ArrayValueLeaves leaves;
  for (uint32_t k = 0; k < MemberLeafCount(v.field, v.depth); ++k) {
    leaves.values.push_back(
        MakeLogic4VecVal(arena, kCharBits, StringLiteralByteAt(kPacked, k)));
  }
  return leaves;
}

uint32_t MemberElementWidth(const StructFieldInfo& field) {
  return field.width / MemberLeafCount(field, 0);
}

std::optional<std::vector<Logic4Vec>> CompatibleItems(const Expr* operand,
                                                      const MemberArrayValue& v,
                                                      SimContext& ctx,
                                                      Arena& arena) {
  if (operand->kind != ExprKind::kIdentifier &&
      operand->kind != ExprKind::kMemberAccess) {
    return std::nullopt;
  }
  const bool kStrings = v.field.type_kind == DataTypeKind::kString;
  const std::tuple kElement(kStrings, IsRealMemberKind(v.field.type_kind),
                            kStrings ? 0 : MemberElementWidth(v.field));
  std::vector<Logic4Vec> items;
  CollectArraySourceLeaves(operand, ctx, arena, items);
  const bool kSameElements =
      std::ranges::all_of(items, [&](const Logic4Vec& item) {
        return std::tuple(item.is_string, item.is_real,
                          item.is_string ? 0 : item.width) == kElement;
      });
  if (items.size() != MemberLeafCount(v.field, v.depth) || !kSameElements)
    return std::nullopt;
  return items;
}

ArrayValueLeaves StreamedLeaves(const MemberArrayValue& v, const Expr* source,
                                SimContext& ctx, Arena& arena) {
  std::optional<std::vector<Logic4Vec>> items;
  if (source->kind == ExprKind::kCast)
    items = CompatibleItems(source->lhs, v, ctx, arena);
  if (!items) {
    items = StreamIntoItems(
        {.count = MemberLeafCount(v.field, v.depth),
         .width = MemberElementWidth(v.field),
         .are_strings = v.field.type_kind == DataTypeKind::kString,
         .loc = v.loc},
        source, ctx, arena);
  }
  if (!items) return {.values = {}, .refused = true};
  if (NonexistentMemberIsZero(v.field, ctx)) {
    for (Logic4Vec& item : *items) {
      item = OwnRhsWords(item, arena);
      CoerceTo2State(item);
    }
  }
  return {.values = std::move(*items), .refused = false};
}

ArrayValueLeaves ValueLeaves(const MemberArrayValue& v, SimContext& ctx,
                             Arena& arena);

ArrayValueLeaves OperandLeaves(const MemberArrayValue& v, const Expr* operand,
                               SimContext& ctx, Arena& arena) {
  return ValueLeaves(
      {.field = v.field, .depth = v.depth, .value = operand, .loc = v.loc}, ctx,
      arena);
}

ArrayValueLeaves ConditionalLeaves(const MemberArrayValue& v, const Expr* cond,
                                   SimContext& ctx, Arena& arena) {
  const Truth kPredicate = TruthOf(EvalExpr(cond->condition, ctx, arena));
  if (kPredicate == Truth::kTrue)
    return OperandLeaves(v, cond->true_expr, ctx, arena);
  if (kPredicate == Truth::kFalse)
    return OperandLeaves(v, cond->false_expr, ctx, arena);
  const ArrayValueLeaves kThen = OperandLeaves(v, cond->true_expr, ctx, arena);
  const ArrayValueLeaves kElse = OperandLeaves(v, cond->false_expr, ctx, arena);
  ArrayValueLeaves merged;
  merged.refused = kThen.refused || kElse.refused;
  if (kThen.values.size() != kElse.values.size()) return merged;
  Variable elem;
  TypeMemberElement(v.field, ctx, elem);
  elem.value = MakeLogic4VecVal(arena, MemberElementWidth(v.field), 0);
  for (size_t k = 0; k < kThen.values.size(); ++k) {
    merged.values.push_back(MergedConditionalElement(
        kThen.values[k], kElse.values[k], elem, arena));
  }
  return merged;
}

ArrayValueLeaves ValueLeaves(const MemberArrayValue& v, SimContext& ctx,
                             Arena& arena) {
  const Expr* value = UnwrapTypedPattern(v.value);
  if (value->kind == ExprKind::kTernary)
    return ConditionalLeaves(v, value, ctx, arena);
  if (value->kind == ExprKind::kAssignmentPattern ||
      value->kind == ExprKind::kConcatenation) {
    return BuiltLeaves(v, value, ctx, arena);
  }
  if (value->kind == ExprKind::kStreamingConcat || IsArrayBitStreamCast(value))
    return StreamedLeaves(v, value, ctx, arena);
  if (const Expr* literal = StringLiteralSource(value))
    return LiteralLeaves(v, literal, ctx, arena);
  ArrayValueLeaves leaves;
  if (auto returned = ArrayValueOfCall(value, ctx, arena)) {
    leaves.values = std::move(returned->elements);
  } else {
    CollectArraySourceLeaves(value, ctx, arena, leaves.values);
  }
  return leaves;
}

}  // namespace

std::optional<Logic4Vec> PackMemberArrayValue(const MemberArrayValue& v,
                                              SimContext& ctx, Arena& arena) {
  const ArrayValueLeaves kTaken = ValueLeaves(v, ctx, arena);
  if (kTaken.refused) return std::nullopt;
  const uint32_t kLeaves = MemberLeafCount(v.field, v.depth);
  if (kTaken.values.size() != kLeaves) {
    ctx.GetDiag().Error(v.loc,
                        "array size mismatch in assignment to fixed-size array",
                        Subclause("7.6"));
    return std::nullopt;
  }
  const uint32_t kWidth = MemberElementWidth(v.field);
  Logic4Vec bits = MakeLogic4VecVal(arena, kWidth * kLeaves, 0);
  for (uint32_t k = 0; k < kLeaves; ++k) {
    DepositBitField(
        bits, (kLeaves - 1 - k) * kWidth,
        MemberStoreBits(kTaken.values[k], v.field.type_kind, kWidth, arena),
        kWidth);
  }
  return bits;
}

bool PackMemberArraySource(const Stmt* stmt, SimContext& ctx, Arena& arena,
                           std::optional<Logic4Vec>& bits) {
  size_t depth = 0;
  const StructFieldInfo* field = MemberArrayOperand(stmt->lhs, ctx, depth);
  if (field == nullptr) return false;
  bits = PackMemberArrayValue({.field = *field,
                               .depth = depth,
                               .value = stmt->rhs,
                               .loc = stmt->range.start},
                              ctx, arena);
  return true;
}

bool TryFillArrayFromValue(const Stmt* stmt, const ArrayInfo& dst,
                           SimContext& ctx, Arena& arena) {
  if (dst.is_dynamic || dst.is_queue || dst.dim_sizes.size() > 1) return false;
  return TryStringLiteralToArray(stmt, dst, ctx, arena);
}

}  // namespace delta
