#include <cstddef>
#include <cstdint>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_specify.h"
#include "simulator/specify_timing_check.h"

namespace delta {

Logic4Word ToggleNotifierOnViolation(Logic4Word current) {
  const bool kPreA = (current.aval & 1u) != 0u;
  const bool kPreB = (current.bval & 1u) != 0u;
  if (kPreB && !kPreA) return Logic4Word{0u, 1u};

  if (kPreA && !kPreB) return Logic4Word{0u, 0u};

  return Logic4Word{1u, 0u};
}

bool IsDeterministicTimingCheckCondition(TimingCheckConditionKind kind) {
  switch (kind) {
    case TimingCheckConditionKind::kPlain:
    case TimingCheckConditionKind::kNegate:
    case TimingCheckConditionKind::kCaseEq:
    case TimingCheckConditionKind::kCaseNeq:
      return true;
    case TimingCheckConditionKind::kEq:
    case TimingCheckConditionKind::kNeq:
      return false;
  }
  return false;
}

bool TimingCheckConditionEnables(TimingCheckConditionKind kind,
                                 Logic4Word conditioning_lsb,
                                 uint8_t scalar_constant_bit) {
  const bool kNown = (conditioning_lsb.bval & 1u) == 0u;
  if (!kNown) {
    return !IsDeterministicTimingCheckCondition(kind);
  }
  const auto kBit = static_cast<uint8_t>(conditioning_lsb.aval & 1u);
  const auto kRhs = static_cast<uint8_t>(scalar_constant_bit & 1u);
  switch (kind) {
    case TimingCheckConditionKind::kPlain:
      return kBit == 1u;
    case TimingCheckConditionKind::kNegate:
      return kBit == 0u;
    case TimingCheckConditionKind::kEq:
    case TimingCheckConditionKind::kCaseEq:
      return kBit == kRhs;
    case TimingCheckConditionKind::kNeq:
    case TimingCheckConditionKind::kCaseNeq:
      return kBit != kRhs;
  }
  return false;
}

static bool IsScalarConstant(const Expr* e) {
  if (e->kind != ExprKind::kIntegerLiteral) return false;
  static constexpr std::string_view kSpellings[] = {
      "1'b0", "1'b1", "1'B0", "1'B1", "'b0", "'b1", "'B0", "'B1", "1", "0"};
  for (std::string_view spelling : kSpellings) {
    if (e->text == spelling) return true;
  }
  return false;
}

static TimingCheckConditionKind ComparisonFormOf(const Expr* condition) {
  if (condition->kind != ExprKind::kBinary) {
    return TimingCheckConditionKind::kPlain;
  }
  TimingCheckConditionKind kind = TimingCheckConditionKind::kPlain;
  switch (condition->op) {
    case TokenKind::kEqEq:
      kind = TimingCheckConditionKind::kEq;
      break;
    case TokenKind::kEqEqEq:
      kind = TimingCheckConditionKind::kCaseEq;
      break;
    case TokenKind::kBangEq:
      kind = TimingCheckConditionKind::kNeq;
      break;
    case TokenKind::kBangEqEq:
      kind = TimingCheckConditionKind::kCaseNeq;
      break;
    default:
      break;
  }
  return IsScalarConstant(condition->rhs) ? kind
                                          : TimingCheckConditionKind::kPlain;
}

TimingCheckConditionClass ClassifyTimingCheckCondition(const Expr* condition) {
  TimingCheckConditionClass result;
  if (condition == nullptr) return result;

  if (condition->kind == ExprKind::kUnary &&
      condition->op == TokenKind::kTilde) {
    result.kind = TimingCheckConditionKind::kNegate;
    return result;
  }

  result.kind = ComparisonFormOf(condition);
  if (result.kind != TimingCheckConditionKind::kPlain) {
    result.scalar_constant_bit =
        static_cast<uint8_t>(condition->rhs->int_val & 1u);
  }
  return result;
}

const Expr* TimingCheckConditioningSignal(const Expr* condition) {
  if (condition == nullptr) return nullptr;
  if (condition->kind == ExprKind::kUnary &&
      condition->op == TokenKind::kTilde) {
    return condition->lhs;
  }
  if (ComparisonFormOf(condition) != TimingCheckConditionKind::kPlain) {
    return condition->lhs;
  }
  return condition;
}

bool TimingCheckUsesDelayedSignals(TimingCheckKind kind) {
  switch (kind) {
    case TimingCheckKind::kSetup:
    case TimingCheckKind::kHold:
    case TimingCheckKind::kSetuphold:
    case TimingCheckKind::kRecovery:
    case TimingCheckKind::kRemoval:
    case TimingCheckKind::kRecrem:
    case TimingCheckKind::kWidth:
    case TimingCheckKind::kPeriod:
    case TimingCheckKind::kNochange:
      return true;

    case TimingCheckKind::kSkew:
    case TimingCheckKind::kFullskew:
    case TimingCheckKind::kTimeskew:
      return false;
  }
  return false;
}

AdjustedNegativeTimingLimit AdjustNegativeTimingCheckLimit(
    int64_t adjusted_limit) {
  if (adjusted_limit <= 0) {
    return {0u, true};
  }
  return {static_cast<uint64_t>(adjusted_limit), false};
}

bool ZeroSmallestNegativeTimingLimit(std::vector<int64_t>& limits) {
  size_t best_index = limits.size();
  for (size_t i = 0; i < limits.size(); ++i) {
    if (limits[i] >= 0) continue;
    if (best_index == limits.size() || limits[i] > limits[best_index]) {
      best_index = i;
    }
  }
  if (best_index == limits.size()) return false;
  limits[best_index] = 0;
  return true;
}

}  // namespace delta
