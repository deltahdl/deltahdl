#include <cmath>
#include <cstdint>
#include <cstring>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/rtlir.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

bool IsConstFuncRealType(const DataType& type) {
  return type.kind == DataTypeKind::kReal ||
         type.kind == DataTypeKind::kShortreal ||
         type.kind == DataTypeKind::kRealtime;
}

static std::optional<bool> RealComparison(TokenKind op, double lhs,
                                          double rhs) {
  switch (op) {
    case TokenKind::kLt:
      return lhs < rhs;
    case TokenKind::kLtEq:
      return lhs <= rhs;
    case TokenKind::kGt:
      return lhs > rhs;
    case TokenKind::kGtEq:
      return lhs >= rhs;
    case TokenKind::kEqEq:
      return lhs == rhs;
    case TokenKind::kBangEq:
      return lhs != rhs;
    case TokenKind::kAmpAmp:
      return lhs != 0.0 && rhs != 0.0;
    case TokenKind::kPipePipe:
      return lhs != 0.0 || rhs != 0.0;
    default:
      return std::nullopt;
  }
}

static std::optional<double> EvalRealComparison(TokenKind op, double lhs,
                                                double rhs) {
  std::optional<bool> result = RealComparison(op, lhs, rhs);
  if (!result) return std::nullopt;
  return static_cast<double>(*result);
}

static std::optional<double> EvalRealBinary(TokenKind op, double lhs,
                                            double rhs) {
  switch (op) {
    case TokenKind::kPlus:
      return lhs + rhs;
    case TokenKind::kMinus:
      return lhs - rhs;
    case TokenKind::kStar:
      return lhs * rhs;
    case TokenKind::kSlash:
      if (rhs == 0.0) return std::nullopt;
      return lhs / rhs;
    case TokenKind::kPower:
      return std::pow(lhs, rhs);
    default:
      return EvalRealComparison(op, lhs, rhs);
  }
}

static std::optional<double> EvalRealUnary(TokenKind op, double operand) {
  switch (op) {
    case TokenKind::kMinus:
      return -operand;
    case TokenKind::kPlus:
      return operand;
    case TokenKind::kBang:
      return operand == 0.0 ? 1.0 : 0.0;
    default:
      return std::nullopt;
  }
}

static std::optional<int64_t> ConstEvalFirstIntArg(const Expr* expr,
                                                   const ScopeMap& scope) {
  if (expr->args.empty()) return std::nullopt;
  return ConstEvalInt(expr->args[0], scope);
}

using RealMathOne = double (*)(double);
using RealMathTwo = double (*)(double, double);

static const std::unordered_map<std::string_view, RealMathOne>&
RealMathOneArg() {
  static const std::unordered_map<std::string_view, RealMathOne> kFunctions = {
      {"$ln", [](double x) { return std::log(x); }},
      {"$log10", [](double x) { return std::log10(x); }},
      {"$exp", [](double x) { return std::exp(x); }},
      {"$sqrt", [](double x) { return std::sqrt(x); }},
      {"$floor", [](double x) { return std::floor(x); }},
      {"$ceil", [](double x) { return std::ceil(x); }},
      {"$sin", [](double x) { return std::sin(x); }},
      {"$cos", [](double x) { return std::cos(x); }},
      {"$tan", [](double x) { return std::tan(x); }},
      {"$asin", [](double x) { return std::asin(x); }},
      {"$acos", [](double x) { return std::acos(x); }},
      {"$atan", [](double x) { return std::atan(x); }},
      {"$sinh", [](double x) { return std::sinh(x); }},
      {"$cosh", [](double x) { return std::cosh(x); }},
      {"$tanh", [](double x) { return std::tanh(x); }},
      {"$asinh", [](double x) { return std::asinh(x); }},
      {"$acosh", [](double x) { return std::acosh(x); }},
      {"$atanh", [](double x) { return std::atanh(x); }},
  };
  return kFunctions;
}

static const std::unordered_map<std::string_view, RealMathTwo>&
RealMathTwoArgs() {
  static const std::unordered_map<std::string_view, RealMathTwo> kFunctions = {
      {"$pow", [](double x, double y) { return std::pow(x, y); }},
      {"$atan2", [](double y, double x) { return std::atan2(y, x); }},
      {"$hypot", [](double x, double y) { return std::hypot(x, y); }},
  };
  return kFunctions;
}

static std::optional<double> ConstEvalRealMathCall(const Expr* expr,
                                                   const ScopeMap& scope) {
  std::vector<double> args;
  for (const Expr* arg : expr->args) {
    std::optional<double> v = ConstEvalReal(arg, scope);
    if (!v) return std::nullopt;
    args.push_back(*v);
  }
  auto one = RealMathOneArg().find(expr->callee);
  if (one != RealMathOneArg().end() && args.size() == 1) {
    return one->second(args[0]);
  }
  auto two = RealMathTwoArgs().find(expr->callee);
  if (two != RealMathTwoArgs().end() && args.size() == 2) {
    return two->second(args[0], args[1]);
  }
  return std::nullopt;
}

static std::optional<double> ConstEvalRealSysCall(const Expr* expr,
                                                  const ScopeMap& scope) {
  if (expr->callee == "$itor") {
    auto iv = ConstEvalFirstIntArg(expr, scope);
    if (!iv) return std::nullopt;
    return static_cast<double>(*iv);
  }
  if (expr->callee == "$bitstoreal") {
    auto iv = ConstEvalFirstIntArg(expr, scope);
    if (!iv) return std::nullopt;
    auto bits = static_cast<uint64_t>(*iv);
    double d = 0.0;
    std::memcpy(&d, &bits, sizeof(d));
    return d;
  }
  if (expr->callee == "$bitstoshortreal") {
    auto iv = ConstEvalFirstIntArg(expr, scope);
    if (!iv) return std::nullopt;
    auto bits = static_cast<uint32_t>(*iv);
    float fv = 0.0F;
    std::memcpy(&fv, &bits, sizeof(fv));
    return static_cast<double>(fv);
  }
  return ConstEvalRealMathCall(expr, scope);
}

static std::optional<double> UnitConstantReal(const Expr* name,
                                              const ScopeMap& scope) {
  if (DeclaresLocalName(name->text) ||
      RegisteredParamNamed(name->text) != nullptr ||
      !NamesScalarUnitParam(name))
    return std::nullopt;
  const std::optional<double> kValue = ConstEvalAggregatePartReal(name, scope);
  if (!kValue) return std::nullopt;
  auto held = scope.find(name->text);
  const bool kHidden =
      held != scope.end() && held->second != std::llround(*kValue);
  return kHidden ? std::nullopt : kValue;
}

static std::optional<double> ConstEvalRealIdentifier(const Expr* expr,
                                                     const ScopeMap& scope) {
  if (expr->scope_prefix == "$unit")
    return ConstEvalAggregatePartReal(expr, scope);
  if (auto local = ConstFuncRealLocal(expr->text)) return local;
  auto it = scope.find(expr->text);
  const RtlirParamDecl* pd = RegisteredParamNamed(expr->text);
  if (pd != nullptr && pd->is_real_value &&
      (it == scope.end() || it->second == pd->resolved_value))
    return pd->resolved_real;
  if (auto unit = UnitConstantReal(expr, scope)) return unit;
  if (it != scope.end()) return static_cast<double>(it->second);
  return std::nullopt;
}

static std::optional<double> ConstEvalRealCast(const Expr* expr,
                                               const ScopeMap& scope) {
  const bool kRealType = expr->text == "shortreal" || expr->text == "real";
  std::optional<double> value =
      kRealType ? ConstEvalReal(expr->lhs, scope) : std::nullopt;
  if (!value || expr->text == "real") return value;
  return static_cast<double>(static_cast<float>(*value));
}

std::optional<double> ConstEvalReal(const Expr* expr, const ScopeMap& scope) {
  if (!expr) return std::nullopt;

  switch (expr->kind) {
    case ExprKind::kRealLiteral:
    case ExprKind::kTimeLiteral:
      return expr->real_val;
    case ExprKind::kIntegerLiteral:
      return static_cast<double>(expr->int_val);
    case ExprKind::kIdentifier:
      return ConstEvalRealIdentifier(expr, scope);
    case ExprKind::kUnary: {
      auto operand = ConstEvalReal(expr->lhs, scope);
      if (!operand) return std::nullopt;
      return EvalRealUnary(expr->op, *operand);
    }
    case ExprKind::kBinary: {
      auto lhs = ConstEvalReal(expr->lhs, scope);
      auto rhs = ConstEvalReal(expr->rhs, scope);
      if (!lhs || !rhs) return std::nullopt;
      return EvalRealBinary(AppliedOperator(expr->op), *lhs, *rhs);
    }
    case ExprKind::kTernary: {
      auto cond = ConstFuncTruth(expr->condition, scope);
      if (!cond) return std::nullopt;
      return ConstEvalReal(*cond ? expr->true_expr : expr->false_expr, scope);
    }
    case ExprKind::kCall:
      if (RegisteredConstFunc(expr) != nullptr)
        return ConstEvalUserCallReal(expr, scope);
      return ConstEvalRealSysCall(expr, scope);
    case ExprKind::kSystemCall:
      return ConstEvalRealSysCall(expr, scope);
    case ExprKind::kSelect:
    case ExprKind::kMemberAccess:
      return ConstEvalAggregatePartReal(expr, scope);
    case ExprKind::kCast:
      return ConstEvalRealCast(expr, scope);
    default:
      return std::nullopt;
  }
}

}  // namespace delta
