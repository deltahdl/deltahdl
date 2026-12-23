#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <iterator>
#include <optional>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/real_math_functions.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/evaluation.h"
#include "simulator/probabilistic_distribution.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

static Logic4Vec EvalRealMath(const Expr* expr,
                              const RealMathFunction& function, SimContext& ctx,
                              Arena& arena) {
  double args[2] = {};
  for (size_t i = 0; i < function.arguments; ++i)
    args[i] = RealValueOf(EvalExpr(expr->args[i], ctx, arena));
  return MakeRealVec(arena, function.value(args[0], args[1]), 64);
}

static double RefUniform(int32_t* seed, int32_t start, int32_t end) {
  const double kD = 0.00000011920928955078125;
  if (*seed == 0) *seed = 259341593;
  auto a = static_cast<double>(start);
  auto b = static_cast<double>(end);
  *seed = static_cast<int32_t>(69069u * static_cast<uint32_t>(*seed) + 1u);
  uint32_t bits = (static_cast<uint32_t>(*seed) >> 9U) | 0x3f800000u;
  float fs = 0.0F;
  std::memcpy(&fs, &bits, sizeof(fs));
  auto c = static_cast<double>(fs);
  c = c + (c * kD);
  c = ((b - a) * (c - 1.0)) + a;
  return c;
}

static double RefNormal(int32_t* seed, int32_t mean, int32_t deviation) {
  double v1 = 0.0, v2 = 0.0, s = 1.0;
  while (s >= 1.0) {
    v1 = RefUniform(seed, -1, 1);
    v2 = RefUniform(seed, -1, 1);
    s = v1 * v1 + v2 * v2;
  }
  s = v1 * std::sqrt(-2.0 * std::log(s) / s);
  return s * static_cast<double>(deviation) + static_cast<double>(mean);
}

static double RefExponential(int32_t* seed, int32_t mean) {
  return -std::log(RefUniform(seed, 0, 1)) * mean;
}

static int32_t RefPoisson(int32_t* seed, int32_t mean) {
  int32_t n = 0;
  double q = -static_cast<double>(mean);
  double p = std::exp(q);
  q = RefUniform(seed, 0, 1);
  while (p < q) {
    n++;
    q = RefUniform(seed, 0, 1) * q;
  }
  return n;
}

static double RefChiSquare(int32_t* seed, int32_t deg_of_free) {
  double x = 0.0;
  if (deg_of_free % 2) {
    x = RefNormal(seed, 0, 1);
    x = x * x;
  } else {
    x = 0.0;
  }
  for (int32_t k = 2; k <= deg_of_free; k += 2) {
    x = x + 2 * RefExponential(seed, 1);
  }
  return x;
}

static double RefT(int32_t* seed, int32_t deg_of_free) {
  double chi2 = RefChiSquare(seed, deg_of_free);
  double div = chi2 / static_cast<double>(deg_of_free);
  double root = std::sqrt(div);
  return RefNormal(seed, 0, 1) / root;
}

static double RefErlangian(int32_t* seed, int32_t k, int32_t mean) {
  double x = 1.0;
  for (int32_t i = 1; i <= k; i++) x = x * RefUniform(seed, 0, 1);
  auto a = static_cast<double>(mean);
  auto b = static_cast<double>(k);
  return -a * std::log(x) / b;
}

int32_t RtlDistRound(double r) {
  if (r >= 0) return static_cast<int32_t>(r + 0.5);
  r = -r;
  return -static_cast<int32_t>(r + 0.5);
}

static int64_t FloorDistDraw(double r) {
  return static_cast<int64_t>(r >= 0 ? r : r - 1);
}

static int32_t RtlDistUniformGeneral(int32_t* seed, int32_t start,
                                     int32_t end) {
  end++;
  int64_t i = FloorDistDraw(RefUniform(seed, start, end));
  if (i < start) i = start;
  if (i >= end) i = end - 1;
  return static_cast<int32_t>(i);
}

static int32_t RtlDistUniformHighEdge(int32_t* seed, int32_t start,
                                      int32_t end) {
  start--;
  int64_t i = FloorDistDraw(RefUniform(seed, start, end) + 1.0);
  if (i > end) i = end;
  return static_cast<int32_t>(i);
}

static int32_t RtlDistUniformFullRange(int32_t* seed, int32_t start,
                                       int32_t end) {
  double r = (RefUniform(seed, start, end) + 2147483648.0) / 4294967295.0;
  r = r * 4294967296.0 - 2147483648.0;
  return static_cast<int32_t>(FloorDistDraw(r));
}

int32_t RtlDistUniform(int32_t* seed, int32_t start, int32_t end) {
  if (start >= end) return start;
  if (end != INT32_MAX) return RtlDistUniformGeneral(seed, start, end);
  if (start != INT32_MIN) return RtlDistUniformHighEdge(seed, start, end);
  return RtlDistUniformFullRange(seed, start, end);
}

int32_t RtlDistNormal(int32_t* seed, int32_t mean, int32_t sd) {
  return RtlDistRound(RefNormal(seed, mean, sd));
}
int32_t RtlDistExponential(int32_t* seed, int32_t mean) {
  if (mean <= 0) return 0;
  return RtlDistRound(RefExponential(seed, mean));
}
int32_t RtlDistPoisson(int32_t* seed, int32_t mean) {
  if (mean <= 0) return 0;
  return RefPoisson(seed, mean);
}
int32_t RtlDistChiSquare(int32_t* seed, int32_t df) {
  if (df <= 0) return 0;
  return RtlDistRound(RefChiSquare(seed, df));
}
int32_t RtlDistT(int32_t* seed, int32_t df) {
  if (df <= 0) return 0;
  return RtlDistRound(RefT(seed, df));
}
int32_t RtlDistErlang(int32_t* seed, int32_t k, int32_t mean) {
  if (k <= 0) return 0;
  return RtlDistRound(RefErlangian(seed, k, mean));
}

void WriteBackDistributionSeed(const Expr* seed_arg, int32_t seed,
                               SimContext& ctx, Arena& arena) {
  if (seed_arg->kind != ExprKind::kIdentifier &&
      seed_arg->kind != ExprKind::kMemberAccess &&
      seed_arg->kind != ExprKind::kSelect) {
    return;
  }
  PerformBlockingAssign(
      seed_arg, MakeLogic4VecVal(arena, 32, static_cast<uint32_t>(seed)), ctx,
      arena);
}

namespace {

struct DistributionFunction {
  std::string_view name;
  size_t arguments;
  std::string_view positive[2];
  int32_t (*draw)(int32_t* seed, int32_t second, int32_t third);
};

constexpr DistributionFunction kDistributions[] = {
    {"$dist_uniform", 3, {"", ""}, RtlDistUniform},
    {"$dist_normal", 3, {"", ""}, RtlDistNormal},
    {"$dist_exponential",
     2,
     {"mean", ""},
     [](int32_t* seed, int32_t mean, int32_t) {
       return RtlDistExponential(seed, mean);
     }},
    {"$dist_poisson",
     2,
     {"mean", ""},
     [](int32_t* seed, int32_t mean, int32_t) {
       return RtlDistPoisson(seed, mean);
     }},
    {"$dist_chi_square",
     2,
     {"degree_of_freedom", ""},
     [](int32_t* seed, int32_t df, int32_t) {
       return RtlDistChiSquare(seed, df);
     }},
    {"$dist_t",
     2,
     {"degree_of_freedom", ""},
     [](int32_t* seed, int32_t df, int32_t) { return RtlDistT(seed, df); }},
    {"$dist_erlang", 3, {"k_stage", "mean"}, RtlDistErlang},
};

int32_t IntegerArgument(const Expr* arg, SimContext& ctx, Arena& arena) {
  return static_cast<int32_t>(
      ConvertRealForKnownLhs(EvalExpr(arg, ctx, arena), false, 32, arena)
          .ToUint64());
}

void WarnUnlessPositive(const Expr* arg, int32_t value, std::string_view what,
                        SimContext& ctx) {
  if (what.empty() || value > 0) return;
  ctx.GetDiag().Warning(
      arg->range.start,
      std::string(what) +
          " argument of a distribution function shall be greater than 0",
      Subclause("20.14.2"));
}

Logic4Vec EvalDistribution(const Expr* expr,
                           const DistributionFunction& function,
                           SimContext& ctx, Arena& arena) {
  int32_t args[3] = {};
  for (size_t i = 0; i < function.arguments; ++i)
    args[i] = IntegerArgument(expr->args[i], ctx, arena);
  for (size_t i = 1; i < function.arguments; ++i)
    WarnUnlessPositive(expr->args[i], args[i], function.positive[i - 1], ctx);
  const int32_t kDraw = function.draw(&args[0], args[1], args[2]);
  WriteBackDistributionSeed(expr->args[0], args[0], ctx, arena);
  Logic4Vec out = MakeLogic4VecVal(arena, 32, static_cast<uint32_t>(kDraw));
  out.is_signed = true;
  return out;
}

}  // namespace

std::optional<Logic4Vec> EvalMathSysCall(const Expr* expr, SimContext& ctx,
                                         Arena& arena, std::string_view name) {
  if (const RealMathFunction* math = FindRealMathFunction(name))
    return EvalRealMath(expr, *math, ctx, arena);
  const auto* distribution =
      std::ranges::find(kDistributions, name, &DistributionFunction::name);
  if (distribution == std::end(kDistributions)) return std::nullopt;
  return EvalDistribution(expr, *distribution, ctx, arena);
}

}  // namespace delta
