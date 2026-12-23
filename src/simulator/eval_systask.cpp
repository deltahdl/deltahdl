#include <bit>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>
#include <utility>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/format_conversion.h"
#include "common/source_loc.h"
#include "common/string_literal.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/class_object.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

static uint32_t CountOnesInVec(const Logic4Vec& val) {
  uint32_t count = 0;
  for (uint32_t i = 0; i < val.nwords; ++i) {
    uint64_t known_ones = val.words[i].aval & ~val.words[i].bval;
    count += static_cast<uint32_t>(std::popcount(known_ones));
  }
  return count;
}

static Logic4Vec EvalClog2(const Expr* expr, SimContext& ctx, Arena& arena) {
  const Logic4Vec kValue = EvalExpr(expr->args[0], ctx, arena);
  uint64_t top_bit = 0;
  for (uint32_t i = 0; i < kValue.nwords; ++i) {
    const uint64_t kOnes = kValue.words[i].aval & ~kValue.words[i].bval;
    if (kOnes == 0) continue;
    top_bit =
        uint64_t{i} * 64 + static_cast<uint64_t>(std::bit_width(kOnes)) - 1;
  }
  const uint64_t kRoundedUp = CountOnesInVec(kValue) > 1 ? 1 : 0;
  return MakeLogic4VecVal(arena, 32, top_bit + kRoundedUp);
}

static Logic4Vec EvalSignCast(const Expr* expr, SimContext& ctx, Arena& arena,
                              bool make_signed) {
  auto val = EvalExpr(expr->args[0], ctx, arena);
  val.is_signed = make_signed;
  return val;
}

static Logic4Vec EvalCountones(const Expr* expr, SimContext& ctx,
                               Arena& arena) {
  auto val = PackBitStreamOperand(expr->args[0], ctx, arena);
  return MakeLogic4VecVal(arena, 32, CountOnesInVec(val));
}

static Logic4Vec EvalOnehot(const Expr* expr, SimContext& ctx, Arena& arena) {
  auto val = PackBitStreamOperand(expr->args[0], ctx, arena);
  uint64_t result = (CountOnesInVec(val) == 1) ? 1 : 0;
  return MakeLogic4VecVal(arena, 1, result);
}

static Logic4Vec EvalOnehot0(const Expr* expr, SimContext& ctx, Arena& arena) {
  auto val = PackBitStreamOperand(expr->args[0], ctx, arena);
  uint64_t result = (CountOnesInVec(val) <= 1) ? 1 : 0;
  return MakeLogic4VecVal(arena, 1, result);
}

static Logic4Vec EvalIsunknown(const Expr* expr, SimContext& ctx,
                               Arena& arena) {
  auto val = PackBitStreamOperand(expr->args[0], ctx, arena);
  return MakeLogic4VecVal(arena, 1, HasUnknownBits(val) ? 1 : 0);
}

static std::string TypenameForVariable(const Variable* var) {
  uint32_t w = var->value.width;

  if (!var->is_4state && var->is_signed && w == 32) return "int";
  std::string base = var->is_4state ? "logic" : "bit";
  if (w <= 1) return base;
  return base + "[" + std::to_string(w - 1) + ":0]";
}

Logic4Vec EvalTypenameOfExpression(const Expr* expr, SimContext& ctx,
                                   Arena& arena) {
  const auto* arg = expr->args[0];

  if (arg->kind == ExprKind::kIdentifier) {
    if (const auto* var = ctx.FindVariable(arg->text)) {
      return StringToLogic4Vec(arena, TypenameForVariable(var));
    }
  }
  return StringToLogic4Vec(arena, "logic");
}

std::string EvalStringArg(const Expr* arg, SimContext& ctx, Arena& arena) {
  std::string text = FormatValueAsString(EvalExpr(arg, ctx, arena));
  std::erase(text, '\0');
  return text;
}

std::string ResolveFormatArg(const Expr* arg, SimContext& ctx, Arena& arena) {
  if (arg->kind == ExprKind::kStringLiteral)
    return StringLiteralChars(arg->text);
  if (ClassifyUnpackedAggregate(arg, ctx) == UnpackedAggregateKind::kByteArray)
    return ByteArrayText(arg->text, ctx);
  return EvalStringArg(arg, ctx, arena);
}

void WarnIfArgCountMismatch(SimContext& ctx, std::string_view task_name,
                            const std::string& fmt, size_t supplied,
                            SourceLoc loc) {
  size_t required = CountFormatConversions(fmt);
  if (supplied == required) return;
  std::string msg = std::string(task_name) + ": format-specifier count (" +
                    std::to_string(required) +
                    ") does not match supplied argument count (" +
                    std::to_string(supplied) + ")";
  ctx.GetDiag().Warning(loc, std::move(msg), Subclause("21.3.3"));
}

static Logic4Vec EvalSformatf(const Expr* expr, SimContext& ctx, Arena& arena) {
  std::string fmt = ResolveFormatArg(expr->args[0], ctx, arena);
  WarnIfArgCountMismatch(ctx, "$sformatf", fmt, expr->args.size() - 1,
                         expr->range.start);
  std::string result = FormatDisplayArgs(expr, 0, fmt, ctx, arena);
  Logic4Vec out = StringToLogic4Vec(arena, result);
  out.is_string = true;
  return out;
}

static Logic4Vec EvalItor(const Expr* expr, SimContext& ctx, Arena& arena) {
  auto val = EvalExpr(expr->args[0], ctx, arena);
  double d = RealValueOf(val);
  if (val.is_real) d = std::round(d);
  return MakeRealVec(arena, d, 64);
}

static Logic4Vec EvalRtoi(const Expr* expr, SimContext& ctx, Arena& arena) {
  auto val = EvalExpr(expr->args[0], ctx, arena);
  auto truncated = static_cast<int64_t>(RealValueOf(val));
  Logic4Vec out = MakeLogic4VecVal(arena, 32, static_cast<uint64_t>(truncated));
  out.is_signed = true;
  return out;
}

static Logic4Vec EvalBitstoreal(const Expr* expr, SimContext& ctx,
                                Arena& arena) {
  auto val = EvalExpr(expr->args[0], ctx, arena);
  Logic4Vec out = MakeLogic4VecVal(arena, 64, val.ToUint64());
  out.is_real = true;
  return out;
}

static Logic4Vec EvalRealtobits(const Expr* expr, SimContext& ctx,
                                Arena& arena) {
  double d = RealValueOf(EvalExpr(expr->args[0], ctx, arena));
  uint64_t bits = 0;
  std::memcpy(&bits, &d, sizeof(double));
  return MakeLogic4VecVal(arena, 64, bits);
}

static uint32_t CountMatchingBits(const Logic4Vec& val, const bool match[4]) {
  uint32_t count = 0;
  for (uint32_t i = 0; i < val.nwords; ++i) {
    uint64_t a = val.words[i].aval;
    uint64_t b = val.words[i].bval;
    if (match[1]) count += static_cast<uint32_t>(std::popcount(a & ~b));
    if (match[0]) count += static_cast<uint32_t>(std::popcount(~a & ~b));
    if (match[3]) count += static_cast<uint32_t>(std::popcount(a & b));
    if (match[2]) count += static_cast<uint32_t>(std::popcount(~a & b));
  }
  if (match[0] && val.width < val.nwords * 64) {
    count -= val.nwords * 64 - val.width;
  }
  return count;
}

static Logic4Vec EvalCountbits(const Expr* expr, SimContext& ctx,
                               Arena& arena) {
  auto val = PackBitStreamOperand(expr->args[0], ctx, arena);
  bool match[4] = {};
  for (size_t i = 1; i < expr->args.size(); ++i) {
    auto pat = ResizeToWidth(EvalExpr(expr->args[i], ctx, arena), 1, arena);
    match[(pat.words[0].aval & 1U) + (pat.words[0].bval & 1U) * 2] = true;
  }
  return MakeLogic4VecVal(arena, 32, CountMatchingBits(val, match));
}

static Logic4Vec EvalShortrealtobits(const Expr* expr, SimContext& ctx,
                                     Arena& arena) {
  auto f = static_cast<float>(RealValueOf(EvalExpr(expr->args[0], ctx, arena)));
  uint32_t fbits = 0;
  std::memcpy(&fbits, &f, sizeof(float));
  return MakeLogic4VecVal(arena, 32, fbits);
}

static Logic4Vec EvalBitstoshortreal(const Expr* expr, SimContext& ctx,
                                     Arena& arena) {
  uint64_t fbits = EvalExpr(expr->args[0], ctx, arena).ToUint64();
  auto result = MakeLogic4VecVal(arena, 32, fbits & 0xFFFFFFFFu);
  result.is_real = true;
  return result;
}

static Logic4Vec EvalConversionSysCall(const Expr* expr, SimContext& ctx,
                                       Arena& arena, std::string_view name) {
  if (name == "$itor") return EvalItor(expr, ctx, arena);
  if (name == "$rtoi") return EvalRtoi(expr, ctx, arena);
  if (name == "$bitstoreal") return EvalBitstoreal(expr, ctx, arena);
  if (name == "$realtobits") return EvalRealtobits(expr, ctx, arena);
  if (name == "$shortrealtobits") return EvalShortrealtobits(expr, ctx, arena);
  if (name == "$bitstoshortreal") return EvalBitstoshortreal(expr, ctx, arena);
  return EvalCountbits(expr, ctx, arena);
}

static bool IsUnboundedClassParam(const std::string& name, SimContext& ctx) {
  const ClassObject* obj = ctx.CurrentThis();
  return obj != nullptr && obj->unbounded_params.count(name) != 0;
}

static Logic4Vec EvalIsunbounded(const Expr* expr, SimContext& ctx,
                                 Arena& arena) {
  const std::string kName = HierarchicalReferenceName(expr->args[0]);
  const bool kUnbounded =
      IsUnboundedClassParam(kName, ctx) || ctx.IsUnboundedParam(kName);
  return MakeLogic4VecVal(arena, 1, kUnbounded ? 1 : 0);
}

Logic4Vec EvalUtilitySysCall(const Expr* expr, SimContext& ctx, Arena& arena,
                             std::string_view name) {
  if (name == "$clog2") return EvalClog2(expr, ctx, arena);
  if (name == "$bits") return EvalBits(expr, ctx, arena);
  if (name == "$signed") return EvalSignCast(expr, ctx, arena, true);
  if (name == "$unsigned") return EvalSignCast(expr, ctx, arena, false);
  if (name == "$countones") return EvalCountones(expr, ctx, arena);
  if (name == "$onehot") return EvalOnehot(expr, ctx, arena);
  if (name == "$onehot0") return EvalOnehot0(expr, ctx, arena);
  if (name == "$isunknown") return EvalIsunknown(expr, ctx, arena);
  if (name == "$isunbounded") return EvalIsunbounded(expr, ctx, arena);
  if (name == "$cast") return EvalCastSysFunc(expr, ctx, arena);
  if (name == "$test$plusargs") return EvalTestPlusargs(expr, ctx, arena);
  if (name == "$value$plusargs") return EvalValuePlusargs(expr, ctx, arena);
  if (name == "$typename") return EvalTypename(expr, ctx, arena);
  if (name == "$sformatf") return EvalSformatf(expr, ctx, arena);
  return EvalConversionSysCall(expr, ctx, arena, name);
}

}  // namespace delta
