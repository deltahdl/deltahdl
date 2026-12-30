#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/type_eval.h"
#include "elaborator/value_kind.h"
#include "parser/ast_expr.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/evaluation.h"
#include "simulator/evaluation_internal.h"
#include "simulator/operand_type.h"
#include "simulator/pattern_match.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"

namespace delta {

namespace {

struct BranchType {
  bool is_real;
  bool is_string;
  bool is_signed;
  uint32_t width;
};

struct BranchContext {
  uint32_t width = 0;
  bool is_unsigned = false;
};

BranchType TypeOfBranch(const Expr* branch, SimContext& ctx) {
  const ValueKind kKind = SimSelfKind(branch, ctx);
  return {kKind == ValueKind::kReal, kKind == ValueKind::kString,
          SimSelfSigned(branch, ctx), SimSelfWidth(branch, ctx)};
}

BranchContext ContextOfBranches(const BranchType& first,
                                const BranchType& second,
                                const BranchContext& outer) {
  if (first.is_real || second.is_real) return {};
  if (first.is_string || second.is_string) return {};
  return {outer.width,
          outer.is_unsigned || !first.is_signed || !second.is_signed};
}

Logic4Vec EvalBranch(const Expr* branch, const BranchContext& context,
                     SimContext& ctx, Arena& arena) {
  Logic4Vec value =
      EvalExprInContext(branch, ctx, arena, context.width, context.is_unsigned);
  if (context.is_unsigned) value.is_signed = false;
  return value;
}

Logic4Vec CombineBranches(const Logic4Vec& first, const Logic4Vec& second,
                          Arena& arena) {
  Logic4Vec result = MakeLogic4Vec(arena, first.width);
  for (uint32_t i = 0; i < result.nwords; ++i) {
    const Logic4Word kFirst = first.words[i];
    const Logic4Word kSecond = second.words[i];
    result.words[i].bval =
        kFirst.bval | kSecond.bval | (kFirst.aval ^ kSecond.aval);
    result.words[i].aval = (kFirst.aval & kSecond.aval) | result.words[i].bval;
  }
  return result;
}

Logic4Vec StructDefault(const StructTypeInfo& layout, Arena& arena) {
  Logic4Vec value = MakeLogic4Vec(arena, layout.total_width);
  for (const StructFieldInfo& field : layout.fields) {
    if (!Is4stateType(field.type_kind)) continue;
    for (uint32_t b = field.bit_offset; b < field.bit_offset + field.width;
         ++b) {
      value.words[b / 64].aval |= uint64_t{1} << (b % 64);
      value.words[b / 64].bval |= uint64_t{1} << (b % 64);
    }
  }
  return value;
}

std::optional<Logic4Vec> NonintegralDefault(const Expr* operand,
                                            const Logic4Vec& value,
                                            SimContext& ctx, Arena& arena) {
  if (operand->kind != ExprKind::kIdentifier) return std::nullopt;
  if (!ctx.GetVariableClassType(operand->text).empty())
    return MakeLogic4VecVal(arena, value.width, kNullClassHandle);
  const StructTypeInfo* layout = ctx.GetVariableStructType(operand->text);
  if (layout == nullptr || layout->is_packed) return std::nullopt;
  return StructDefault(*layout, arena);
}

Logic4Vec StringValue(const std::string& text, Arena& arena) {
  Logic4Vec value = StringToLogic4Vec(arena, text);
  value.is_string = true;
  return value;
}

Logic4Vec ChosenBranch(Logic4Vec chosen, const BranchType& other,
                       const BranchContext& context, Arena& arena) {
  if (chosen.is_real || chosen.is_string) return chosen;
  if (other.is_string) return StringValue(Logic4VecToString(chosen), arena);
  if (other.is_real) return MakeRealVec(arena, RealValueOf(chosen), 64);
  const uint32_t kWidth = std::max({chosen.width, other.width, context.width});
  if (chosen.width == kWidth) return chosen;
  return ExtendVec(chosen, kWidth, chosen.is_signed, arena);
}

Logic4Vec MergedStrings(const Logic4Vec& first, const Logic4Vec& second,
                        Arena& arena) {
  const std::string kFirst = Logic4VecToString(first);
  const bool kEqual = kFirst == Logic4VecToString(second);
  return StringValue(kEqual ? kFirst : "", arena);
}

Logic4Vec MergedBranches(Logic4Vec first, Logic4Vec second,
                         const std::optional<Logic4Vec>& nonintegral_default,
                         const BranchContext& context, Arena& arena) {
  if (first.is_real || second.is_real) {
    const double kFirst = RealValueOf(first);
    return MakeRealVec(arena, kFirst == RealValueOf(second) ? kFirst : 0.0, 64);
  }
  const bool kSigned = !context.is_unsigned;
  const uint32_t kWidth = std::max({first.width, second.width, context.width});
  if (first.width < kWidth) first = ExtendVec(first, kWidth, kSigned, arena);
  if (second.width < kWidth) second = ExtendVec(second, kWidth, kSigned, arena);
  const bool kEqual = !HasUnknownBits(first) && !HasUnknownBits(second) &&
                      EvalCaseEquality(first, second);
  if (nonintegral_default) return kEqual ? first : *nonintegral_default;
  Logic4Vec result = kEqual ? first : CombineBranches(first, second, arena);
  result.is_signed = kSigned;
  return result;
}

}  // namespace

Logic4Vec EvalTernary(const Expr* expr, SimContext& ctx, Arena& arena,
                      uint32_t context_width, bool unsigned_context) {
  const BranchType kSecondType = TypeOfBranch(expr->false_expr, ctx);
  const bool kBinds = PatternBindsIdentifiers(expr->condition);
  if (kBinds) ctx.PushScope();
  const Truth kPredicate = EvalPredicateTruth(expr->condition, ctx, arena);
  if (kBinds && kPredicate == Truth::kFalse)
    BindPatternTypes(expr->condition, ctx, arena);
  const BranchType kFirstType = TypeOfBranch(expr->true_expr, ctx);
  const BranchContext kContext = ContextOfBranches(
      kFirstType, kSecondType, {context_width, unsigned_context});
  Logic4Vec first;
  if (kPredicate != Truth::kFalse)
    first = EvalBranch(expr->true_expr, kContext, ctx, arena);
  std::optional<Logic4Vec> nonintegral_default;
  if (kPredicate == Truth::kAmbiguous)
    nonintegral_default =
        NonintegralDefault(expr->true_expr, first, ctx, arena);
  if (kBinds) ctx.PopScope();
  if (kPredicate == Truth::kTrue)
    return ChosenBranch(first, kSecondType, kContext, arena);
  Logic4Vec second = EvalBranch(expr->false_expr, kContext, ctx, arena);
  if (kPredicate == Truth::kFalse)
    return ChosenBranch(second, kFirstType, kContext, arena);
  if (first.is_string || second.is_string)
    return MergedStrings(first, second, arena);
  return MergedBranches(first, second, nonintegral_default, kContext, arena);
}

}  // namespace delta
