#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>
#include <utility>

#include "builders_ast.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_array_method_places.h"
#include "helpers_class_object.h"
#include "helpers_operand_sweep.h"
#include "helpers_scheduler.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "simulator/class_object.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(EvalSteps, ShiftAmountSelfDetermined) {
  SimFixture f;
  MakeVar(f, "v", 8, 0x01);
  MakeVar(f, "sh", 4, 3);
  auto* expr = MakeBinary(f.arena, TokenKind::kLtLt, MakeId(f.arena, "v"),
                          MakeId(f.arena, "sh"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0x08u);
  EXPECT_EQ(result.width, 8u);
}

TEST(EvalSteps, RelationalOperandsMutuallyDetermined) {
  SimFixture f;
  MakeVar(f, "r4", 4, 0xF);
  MakeVar(f, "r8", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kEqEq, MakeId(f.arena, "r4"),
                          MakeId(f.arena, "r8"));
  auto result = EvalExpr(expr, f.ctx, f.arena);

  EXPECT_EQ(result.ToUint64(), 1u);
}

TEST(EvalSteps, TernaryCondSelfDetermined) {
  SimFixture f;
  MakeVar(f, "cond", 8, 0xFF);
  MakeVar(f, "tv", 8, 42);
  MakeVar(f, "fv", 4, 0);
  auto* tern = f.arena.Create<Expr>();
  tern->kind = ExprKind::kTernary;
  tern->condition = MakeId(f.arena, "cond");
  tern->true_expr = MakeId(f.arena, "tv");
  tern->false_expr = MakeId(f.arena, "fv");
  auto result = EvalExpr(tern, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 42u);
}

TEST(EvalSteps, WidthPropFromContext) {
  SimFixture f;

  auto* va = f.ctx.CreateVariable("wa", 4);
  va->value = MakeLogic4VecVal(f.arena, 4, 0xF);
  auto* vb = f.ctx.CreateVariable("wb", 4);
  vb->value = MakeLogic4VecVal(f.arena, 4, 1);
  auto* expr = MakeBinary(f.arena, TokenKind::kPlus, MakeId(f.arena, "wa"),
                          MakeId(f.arena, "wb"));

  auto r1 = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(r1.ToUint64(), 0u);

  auto r2 = EvalExpr(expr, f.ctx, f.arena, 8);
  EXPECT_EQ(r2.ToUint64(), 0x10u);
  EXPECT_EQ(r2.width, 8u);
}

TEST(EvalSteps, AssignmentContextWidthPreservesCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] a, b;\n"
      "  logic [16:0] sumB;\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "    sumB = a + b;\n"
      "  end\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x10000u);
}

TEST(EvalSteps, ContextWidthPropagatesForMultiplication) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    a = 4'hF;\n"
      "    result = a * a;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0xE1u);
}

TEST(EvalSteps, SubtractionContextWidthPreservesBorrow) {
  SimFixture f;

  MakeVar(f, "sa", 8, 0);
  MakeVar(f, "sb", 8, 1);
  auto* expr = MakeBinary(f.arena, TokenKind::kMinus, MakeId(f.arena, "sa"),
                          MakeId(f.arena, "sb"));

  auto r1 = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(r1.ToUint64(), 0xFFu);
  EXPECT_EQ(r1.width, 8u);

  auto r2 = EvalExpr(expr, f.ctx, f.arena, 16);
  EXPECT_EQ(r2.ToUint64(), 0xFFFFu);
  EXPECT_EQ(r2.width, 16u);
}

TEST(EvalSteps, DivisionContextWidthFromLhs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    a = 4'hF;\n"
      "    result = a / 1;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xFu);
  EXPECT_EQ(var->value.width, 8u);
}

TEST(EvalSteps, ModulusContextWidthFromLhs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    a = 4'hF;\n"
      "    result = a % 4'hB;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 4u);
  EXPECT_EQ(var->value.width, 8u);
}

TEST(EvalSteps, BitwiseAndContextWidthFromLhs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a, b;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    a = 4'hF;\n"
      "    b = 4'hA;\n"
      "    result = a & b;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAu);
  EXPECT_EQ(var->value.width, 8u);
}

TEST(EvalSteps, BitwiseOrContextWidthFromLhs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a, b;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    a = 4'h5;\n"
      "    b = 4'hA;\n"
      "    result = a | b;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xFu);
  EXPECT_EQ(var->value.width, 8u);
}

TEST(EvalSteps, BitwiseXorContextWidthFromLhs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a, b;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    a = 4'hF;\n"
      "    b = 4'h3;\n"
      "    result = a ^ b;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xCu);
  EXPECT_EQ(var->value.width, 8u);
}

TEST(EvalSteps, ComparisonResultWidthIgnoresContext) {
  SimFixture f;
  MakeVar(f, "ca", 8, 5);
  MakeVar(f, "cb", 8, 10);
  auto* expr = MakeBinary(f.arena, TokenKind::kLt, MakeId(f.arena, "ca"),
                          MakeId(f.arena, "cb"));
  auto result = EvalExpr(expr, f.ctx, f.arena, 16);
  EXPECT_EQ(result.width, 1u);
  EXPECT_EQ(result.ToUint64(), 1u);
}

TEST(EvalSteps, EqualityResultWidthIgnoresContext) {
  SimFixture f;
  MakeVar(f, "ea", 8, 7);
  MakeVar(f, "eb", 8, 7);
  auto* expr = MakeBinary(f.arena, TokenKind::kEqEq, MakeId(f.arena, "ea"),
                          MakeId(f.arena, "eb"));
  auto result = EvalExpr(expr, f.ctx, f.arena, 16);
  EXPECT_EQ(result.width, 1u);
  EXPECT_EQ(result.ToUint64(), 1u);
}

TEST(EvalSteps, SignedComparisonResultZeroExtendedNotSignExtended) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] a, b;\n"
      "  logic signed [7:0] result;\n"
      "  initial begin\n"
      "    a = -4'sd1;\n"
      "    b = 4'sd0;\n"
      "    result = (a < b);\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x01u);
}

TEST(EvalSteps, SignedRelationalOperandsSignExtendToSharedWidth) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] a;\n"
      "  logic signed [7:0] b;\n"
      "  logic result;\n"
      "  initial begin\n"
      "    a = -4'sd1;\n"
      "    b = 8'sd5;\n"
      "    result = (a < b);\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(EvalSteps, SignedEqualityOperandsSignExtendToSharedWidth) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] a;\n"
      "  logic signed [7:0] b;\n"
      "  logic result;\n"
      "  initial begin\n"
      "    a = -4'sd1;\n"
      "    b = -8'sd1;\n"
      "    result = (a == b);\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(EvalSteps, TernaryBranchesReceiveContextWidth) {
  SimFixture f;
  MakeVar(f, "tc", 1, 1);
  MakeVar(f, "ta", 4, 0xF);
  MakeVar(f, "tb", 4, 0xA);
  auto* tern = f.arena.Create<Expr>();
  tern->kind = ExprKind::kTernary;
  tern->condition = MakeId(f.arena, "tc");
  tern->true_expr = MakeId(f.arena, "ta");
  tern->false_expr = MakeId(f.arena, "tb");
  auto result = EvalExpr(tern, f.ctx, f.arena, 8);
  EXPECT_EQ(result.width, 8u);
  EXPECT_EQ(result.ToUint64(), 0x0Fu);
}

TEST(EvalSteps, AnUnsignedOperandReachesTheSignedBranchThatIsChosen) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic signed [3:0] p = -1, q = -2;\n"
                       "  logic signed [7:0] s = 0;\n"
                       "  logic [7:0] u = 0;\n"
                       "  logic c = 1;\n"
                       "  int first, second, kept;\n"
                       "  initial begin\n"
                       "    first = u + (c ? p : q);\n"
                       "    second = u + (!c ? p : q);\n"
                       "    kept = s + (c ? p : q);\n"
                       "    $display(\"%0d %0d %0d\", first, second, kept);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "15 14 -1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EvalSteps, SignedOperandSignExtendsInWiderContext) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] s;\n"
      "  logic signed [7:0] result;\n"
      "  initial begin\n"
      "    s = -4'sd1;\n"
      "    result = s + s;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xFEu);
}

TEST(EvalSteps, MixedSignedAndUnsignedOperandUsesUnsignedExtension) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] s;\n"
      "  logic [3:0] u;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    s = -4'sd1;\n"
      "    u = 4'd1;\n"
      "    result = s + u;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x10u);
}

TEST(EvalSteps, IntegerContextOperandConvertedToRealForRealResultOperator) {
  double result = RunAndGetReal(
      "module t;\n"
      "  int i;\n"
      "  real r;\n"
      "  real result;\n"
      "  initial begin\n"
      "    i = 255;\n"
      "    r = 0.5;\n"
      "    result = i + r;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_DOUBLE_EQ(result, 255.5);
}

TEST(EvalSteps, RelationalWithRealOperandComparesInRealAndYieldsOneBit) {
  uint64_t result = RunAndGet(
      "module t;\n"
      "  real r;\n"
      "  int i;\n"
      "  logic result;\n"
      "  initial begin\n"
      "    r = 3.5;\n"
      "    i = 3;\n"
      "    result = (r > i);\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(result, 1u);
}

TEST(EvalSteps, UnsignedOperandZeroExtendsInWiderContext) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] u;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    u = 4'hF;\n"
      "    result = u + u;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x1Eu);
}

TEST(EvalSteps, SignedParameterOperandSignExtendsInWiderContext) {
  uint64_t r = RunAndGet(
      "module t;\n"
      "  parameter signed [3:0] P = -4'sd1;\n"
      "  logic signed [7:0] r;\n"
      "  initial r = P + P;\n"
      "endmodule\n",
      "r");
  EXPECT_EQ(r, 0xFEu);
}

TEST(EvalSteps, RealEqualityOperandPullsIntegerPartnerIntoRealCompare) {
  uint64_t result = RunAndGet(
      "module t;\n"
      "  real r;\n"
      "  int i;\n"
      "  logic result;\n"
      "  initial begin\n"
      "    r = 2.5;\n"
      "    i = 2;\n"
      "    result = (r != i);\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(result, 1u);
}

TEST(ExpressionTypePropagationSim, UnsignedOperandPropagatesItsTypeDown) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef enum {A, B} e_t;\n"
                 "  logic signed [3:0] s = -1;\n"
                 "  logic [3:0] u = 1;\n"
                 "  real rv = 2.0;\n"
                 "  logic c = 1;\n"
                 "  logic [7:0] r [1:18];\n"
                 "  logic [7:0] q1, q2, q3, q4;\n"
                 "  initial begin\n"
                 "    r[1] = (s + s) + u;\n"
                 "    r[2] = -s + u;\n"
                 "    r[3] = c ? -s : u;\n"
                 "    r[4] = (s <<< 1) + u;\n"
                 "    r[5] = (s + 4'sd1) + 8'd0;\n"
                 "    r[6] = (s + 1) + s;\n"
                 "    r[7] = (!s) + s;\n"
                 "    r[8] = (&s) + s;\n"
                 "    r[9] = {s} + s;\n"
                 "    r[10] = (s < u) + s;\n"
                 "    r[11] = (c ? s : s) + s;\n"
                 "    q1 = rv + s;\n"
                 "    r[13] = s[1:0] + s;\n"
                 "    r[14] = B + s;\n"
                 "    r[15] = (s <<< 1) + s;\n"
                 "    q2 = (rv + s) + u;\n"
                 "    q3 = (-rv) + u;\n"
                 "    q4 = c ? rv : u;\n"
                 "    for (int i = 1; i <= 18; i++) $write(\"%h \", r[i]);\n"
                 "    $display(\"%h %h %h %h\", q1, q2, q3, q4);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1f f2 f1 1f 10 ff 0f 10 1e 0f fe xx 12 00 fd xx xx xx 01 02 ff 02\n");
}

struct SumBesideOperand {
  std::string_view type;
  std::string_view in_module;
  std::string_view in_method;
};

std::string SumsWith(std::string_view list) {
  std::string text;
  for (size_t at = 0; at < list.size();) {
    const size_t kEnd = std::min(list.find(';', at), list.size());
    const std::string_view kOperand = list.substr(at, kEnd - at);
    text += std::format(
        "    r = (a + b) + {0}; $write(\"%0d\", r);\n"
        "    r = {0} + (a + b); $display(\" %0d\", r);\n",
        kOperand);
    at = kEnd + 1;
  }
  return text;
}

std::string RunSums(const SumBesideOperand& sums, SimFixture& f) {
  constexpr std::string_view kDesign =
      "package pk; TYPE v = 1; endpackage\n"
      "interface bus; TYPE v = 1; endinterface\n"
      "module leaf; TYPE v = 1; endmodule\n"
      "typedef logic signed [7:0] sb;\n"
      "class C;\n"
      "  typedef TYPE own_t;\n"
      "  byte a = -1, b = -1;\n"
      "  int r;\n"
      "  TYPE p = 1;\n"
      "  own_t o = 1;\n"
      "  static TYPE sp = 1;\n"
      "  TYPE arr [2] = '{1, 1};\n"
      "  sb [1:0] parts = 16'h0101;\n"
      "  function TYPE f(); return 1; endfunction\n"
      "  function void own();\n"
      "IN_METHOD  endfunction\n"
      "endclass\n"
      "class D #(type T = int);\n"
      "  byte a = -1, b = -1;\n"
      "  int r;\n"
      "  T t = 1;\n"
      "  function void own();\n"
      "IN_GENERIC  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  typedef struct { int n; TYPE v; TYPE arr [2]; sb [1:0] parts; } rec;\n"
      "  parameter int ONE = 1;\n"
      "  byte a = -1, b = -1;\n"
      "  int r;\n"
      "  TYPE q [$] = '{1}, aa [string], grid [2][2], rows [$][$];\n"
      "  sb [1:0] held [$];\n"
      "  string text = \"\\001\";\n"
      "  rec s;\n"
      "  C h = new;\n"
      "  D #(TYPE) d = new;\n"
      "  leaf u();\n"
      "  bus i();\n"
      "  for (genvar g = 0; g < 2; g++) begin : gen\n"
      "    TYPE v = 1;\n"
      "  end\n"
      "  initial #1 begin\n"
      "    automatic TYPE local_row [2], local_grid [2][2];\n"
      "    aa[\"k\"] = 1;\n"
      "    grid[1][0] = 1;\n"
      "    rows.push_back('{1});\n"
      "    held.push_back(16'h0101);\n"
      "    local_row[1] = 1;\n"
      "    local_grid[0][1] = 1;\n"
      "    s.v = 1;\n"
      "    s.arr[1] = 1;\n"
      "    s.parts = 16'h0101;\n"
      "IN_MODULE    h.own();\n"
      "    d.own();\n"
      "  end\n"
      "endmodule\n";
  std::string design(kDesign);
  design = EveryMarkReplaced(design, "IN_METHOD", SumsWith(sums.in_method));
  design = EveryMarkReplaced(design, "IN_GENERIC", SumsWith("t;this.t"));
  design = EveryMarkReplaced(design, "IN_MODULE", SumsWith(sums.in_module));
  return RunCapture(EveryMarkReplaced(design, "TYPE", sums.type), f);
}

std::string LineTimes(std::string_view line, size_t count) {
  std::string lines;
  for (size_t i = 0; i < count; ++i) lines += line;
  return lines;
}

constexpr std::string_view kTypedInAModule =
    "q[0];aa[\"k\"];grid[1][0];rows[0][0];s.v;s.arr[1];h.p;h.o;h.sp;C::sp;"
    "h.arr[1];h.f();h.f;u.v;i.v;gen[1].v;gen[ONE].v;pk::v;"
    "(pk::v : pk::v : pk::v);local_row[1];local_grid[0][1]";
constexpr std::string_view kTypedInAMethod =
    "p;o;sp;arr[1];this.p;this.arr[1];f()";

size_t Listed(std::string_view list) {
  return static_cast<size_t>(std::ranges::count(list, ';')) + 1;
}

TEST(ExpressionTypePropagationSim, AnUnsignedOperandOfAnyFormMakesTheSumSo) {
  SimFixture f;
  EXPECT_EQ(RunSums({.type = "byte unsigned",
                     .in_module = kTypedInAModule,
                     .in_method = kTypedInAMethod},
                    f),
            LineTimes("511 511\n",
                      Listed(kTypedInAModule) + Listed(kTypedInAMethod) + 2));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExpressionTypePropagationSim, ASignedOperandOfAnyFormLeavesTheSumSo) {
  SimFixture f;
  EXPECT_EQ(RunSums({.type = "byte",
                     .in_module = kTypedInAModule,
                     .in_method = kTypedInAMethod},
                    f),
            LineTimes("-1 -1\n",
                      Listed(kTypedInAModule) + Listed(kTypedInAMethod) + 2));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExpressionTypePropagationSim, ASelectWithinASignedOperandIsUnsigned) {
  constexpr std::string_view kParts =
      "q[0][0];q[0][1:0];h.p[0];h.p[1:0];s.v[0];u.v[0];(a inside {-1});"
      "h.parts[0 +: 1];held[0][1 -: 1];held[0][0][0];{(s.v : s.v : s.v)}";
  SimFixture f;
  EXPECT_EQ(
      RunSums({.type = "byte", .in_module = kParts, .in_method = "p[0]"}, f),
      LineTimes("511 511\n", Listed(kParts) + 1) + LineTimes("-1 -1\n", 2));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExpressionTypePropagationSim, AnElementOfANamedSignedTypeIsSigned) {
  constexpr std::string_view kElements =
      "held[0][0];h.parts[0];s.parts[1];text[0]";
  SimFixture f;
  EXPECT_EQ(
      RunSums({.type = "byte", .in_module = kElements, .in_method = "parts[1]"},
              f),
      LineTimes("-1 -1\n", Listed(kElements) + 3));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExpressionTypePropagationSim, AMinTypMaxOperandTakesTheChosenValuesType) {
  constexpr const char* kSource =
      "module t;\n"
      "  byte a = -1, b = -1;\n"
      "  byte unsigned u = 1;\n"
      "  int r, s;\n"
      "  initial begin\n"
      "    r = (a + b) + (u : a : a);\n"
      "    s = (a : a + b : a) + u;\n"
      "    $display(\"%0d %0d\", r, s);\n"
      "  end\n"
      "endmodule\n";
  for (const auto& [kMode, kShown] : {std::pair{DelayMode::kMin, "511 256\n"},
                                      std::pair{DelayMode::kTyp, "-3 511\n"},
                                      std::pair{DelayMode::kMax, "-3 256\n"}}) {
    SimFixture f;
    f.ctx.SetDelayMode(kMode);
    EXPECT_EQ(RunCapture(kSource, f), kShown);
  }
}

TEST(ExpressionTypePropagationSim, APropertyOfAnUndeclaredClassKeepsItsValue) {
  SimFixture f;
  ClassObject* object = MakeObj(f, MakeClassType(f, "C", {"p"})).second;
  object->properties["p"] = MakeLogic4VecVal(f.arena, 32, 3);
  f.ctx.PushThis(object);
  const Expr* sum = MakeBinary(f.arena, TokenKind::kPlus, MakeId(f.arena, "p"),
                               MakeId(f.arena, "p"));
  EXPECT_EQ(EvalExpr(sum, f.ctx, f.arena).ToUint64(), 6u);
  f.ctx.PopThis();
}

std::string RunSumsOfForms(std::string_view operands, SimFixture& f) {
  constexpr std::string_view kDesign =
      "typedef logic signed [7:0] sb;\n"
      "typedef sb [1:0] parts_t;\n"
      "typedef sb [1:0] rows_t [2];\n"
      "typedef enum byte {ONE = 1, TWO = 2, NEG = -3} es_t;\n"
      "typedef enum bit [7:0] {LOW = 1, HIGH = 2} eu_t;\n"
      "typedef struct { parts_t q; byte arr [2]; byte unsigned uarr [2];\n"
      "  logic signed [7:0] r; sb m; sb [1:0][1:0] grid; } rec_t;\n"
      "class C;\n"
      "  es_t e = ONE;\n"
      "  function parts_t f(); return 16'hFF01; endfunction\n"
      "  function byte one(); return 1; endfunction\n"
      "  function byte unsigned uone(); return 1; endfunction\n"
      "  function C me(); return this; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  byte a = -1, b = -1;\n"
      "  int r;\n"
      "  byte sq [$] = '{1}, sf [2] = '{1, 0}, sa [string] = '{\"k\": 1};\n"
      "  byte unsigned uq [$] = '{1};\n"
      "  byte pops [$] = '{1, 1, 1, 1};\n"
      "  byte unsigned upops [$] = '{1, 1, 1, 1};\n"
      "  sb v = 1;\n"
      "  parts_t w = 16'hFF01;\n"
      "  es_t es = ONE;\n"
      "  eu_t eu = LOW;\n"
      "  rec_t s;\n"
      "  event ev;\n"
      "  C h = new;\n"
      "  function automatic parts_t f(); return 16'hFF01; endfunction\n"
      "  function automatic rows_t rows();\n"
      "    return '{16'h0000, 16'h0001};\n"
      "  endfunction\n"
      "  function automatic es_t fe(); return TWO; endfunction\n"
      "  initial begin\n"
      "    s.q = 16'hFF01;\n"
      "    s.arr[0] = 1;\n"
      "    s.arr[1] = 0;\n"
      "    s.uarr[0] = 1;\n"
      "    s.uarr[1] = 0;\n"
      "    s.r = 1;\n"
      "    s.m = 1;\n"
      "    s.grid = 32'hFF01_0001;\n"
      "    -> ev;\n";
  return RunCapture(
      std::string(kDesign) + SumsWith(operands) + "  end\nendmodule\n", f);
}

TEST(ExpressionTypePropagationSim, ASignedResultOfAnyMethodLeavesTheSumSo) {
  constexpr std::string_view kSigned =
      "f()[0];h.f()[0];h.me().f()[0];s.q[0];w[0];h.me().one();h.one;"
      "sq.sum();sq.sum;sf.sum();sa.sum();s.arr.sum();(sq.sum() with (item));"
      "(uq.sum() with (byte'(item)));pops.pop_front();pops.pop_back();"
      "es.first();es.first;es.next(3);es.prev(3);es.next().prev();h.e.first();"
      "fe().first();es_t'(2).first();s.grid[0][0]";
  SimFixture f;
  EXPECT_EQ(RunSumsOfForms(kSigned, f), LineTimes("-1 -1\n", Listed(kSigned)));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExpressionTypePropagationSim, AnUnsignedResultOfAnyMethodMakesTheSumSo) {
  constexpr std::string_view kUnsigned =
      "f()[0 +: 1];w[0 +: 1];rows()[1];h.uone();h.uone;h.me().uone();"
      "uq.sum();uq.sum;s.uarr.sum();(sq.sum() with "
      "(unsigned'(item)));upops.pop_front();"
      "upops.pop_back();eu.first();eu.first;eu.next(2);ev.triggered;"
      "ev.triggered();{v, v}[0];{v}[7:0];{2{v}}[0];s.r[0];s.m[0];s.grid[0]";
  SimFixture f;
  EXPECT_EQ(RunSumsOfForms(kUnsigned, f),
            LineTimes("511 511\n", Listed(kUnsigned)));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExpressionTypePropagationSim, ANegativeElementIsSignExtendedInASum) {
  constexpr std::string_view kNegative =
      "f()[1];h.f()[1];s.q[1];w[1];s.grid[1][1]";
  SimFixture f;
  EXPECT_EQ(RunSumsOfForms(kNegative, f),
            LineTimes("-3 -3\n", Listed(kNegative)));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExpressionTypePropagationSim,
     APropertyTakesTheTypeItsBasesParameterGivesIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B #(type T = byte unsigned);\n"
          "  T p = 1;\n"
          "  byte a = -1, b = -1;\n"
          "  function int total(); return (a + b) + p; endfunction\n"
          "endclass\n"
          "class D #(type P = B #(byte)) extends P;\n"
          "endclass\n"
          "module t;\n"
          "  B plain = new;\n"
          "  D narrowed = new;\n"
          "  initial $display(\"%0d %0d\", plain.total(), narrowed.total());\n"
          "endmodule\n",
          f),
      "511 -1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

std::string ShownAsReals(std::string_view declarations,
                         std::initializer_list<std::string_view> expressions,
                         SimFixture& f) {
  std::string src(declarations);
  src.append("  real s;\n  initial begin\n");
  for (const std::string_view kExpression : expressions) {
    src.append("    s = ")
        .append(kExpression)
        .append("; $write(\"%0.1f \", s);\n");
  }
  src.append("  end\nendmodule\n");
  return RunCapture(src, f);
}

constexpr std::string_view kSumThatOverflows =
    "module t;\n"
    "  bit [15:0] x = 16'hFFFF, y = 2;\n"
    "  bit on = 1;\n"
    "  real r = 2.0;\n";

TEST(RealOperatorOperands, AnIntegralSumDropsItsCarryOnEitherSide) {
  SimFixture f;
  EXPECT_EQ(ShownAsReals(kSumThatOverflows,
                         {"r + (x + y)", "r - (x + y)", "r * (x + y)",
                          "r / (x + y)", "(x + y) + r", "(x + y) - r",
                          "(x + y) * r", "(x + y) / r", "(x + y) ** r"},
                         f),
            "3.0 1.0 2.0 2.0 3.0 -1.0 2.0 0.5 1.0 ");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RealOperatorOperands, ARealDeeperInTheExpressionReachesTheSum) {
  SimFixture f;
  EXPECT_EQ(ShownAsReals(kSumThatOverflows,
                         {"(r * 2) + (x + y)", "(x + y) + r * 2",
                          "-(r + (x + y))", "r + (x + y) * y",
                          "r + (x + y) + (x + y)", "(on ? r : x) + (x + y)"},
                         f),
            "5.0 5.0 -3.0 4.0 4.0 3.0 ");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RealOperatorOperands, EachFormOfRealOperandLeavesTheSumItsOwnWidth) {
  constexpr std::string_view kForms =
      "class C;\n"
      "  bit [15:0] x = 16'hFFFF, y = 2;\n"
      "  real p = 0.5;\n"
      "  function real m(); return p; endfunction\n"
      "  function real bare(); return p + (x + y); endfunction\n"
      "  function real by_this(); return this.p + (x + y); endfunction\n"
      "  function real by_call(); return m() + (x + y); endfunction\n"
      "endclass\n"
      "module t;\n"
      "  typedef struct { real m; shortreal n; } rec_t;\n"
      "  parameter real P = 0.5;\n"
      "  localparam Q = 0.5;\n"
      "  bit [15:0] x = 16'hFFFF, y = 2;\n"
      "  real v = 0.5;\n"
      "  real a [2] = '{0.0, 0.5};\n"
      "  real q [$] = '{0.5};\n"
      "  real k [string] = '{\"k\": 0.5};\n"
      "  rec_t rec = '{m: 0.5, n: 0.5};\n"
      "  shortreal sr = 0.5;\n"
      "  realtime rt = 0.5;\n"
      "  C c = new;\n"
      "  function real f(); return 0.5; endfunction\n";
  SimFixture f;
  EXPECT_EQ(ShownAsReals(
                kForms,
                {"0.5 + (x + y)", "v + (x + y)", "P + (x + y)", "Q + (x + y)",
                 "a[1] + (x + y)", "q[0] + (x + y)", "k[\"k\"] + (x + y)",
                 "rec.m + (x + y)", "rec.n + (x + y)", "c.p + (x + y)",
                 "c.m() + (x + y)", "f() + (x + y)", "real'(sr) + (x + y)",
                 "shortreal'(v) + (x + y)", "sr + (x + y)", "rt + (x + y)",
                 "c.bare()", "c.by_this()", "c.by_call()"},
                f),
            LineTimes("1.5 ", 19));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RealOperatorOperands, TheSumBesideARealInAComparisonKeepsItsWidth) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  bit [15:0] x = 16'hFFFF, y = 2;\n"
                 "  real one = 1.0, more = 1.5;\n"
                 "  initial begin\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", one == x + y,\n"
                 "             one != x + y, more > x + y, more < x + y,\n"
                 "             more >= x + y, one <= x + y);\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", x + y == one,\n"
                 "             x + y != one, x + y > more, x + y < more,\n"
                 "             x + y >= one, x + y <= more);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 0 1 0 1 1\n1 0 0 1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RealOperatorOperands, ASignedOperandKeepsItsSignBesideAnUnsignedOne) {
  SimFixture f;
  EXPECT_EQ(ShownAsReals("module t;\n"
                         "  bit signed [3:0] n = -1, m = 1;\n"
                         "  bit [15:0] u = 2;\n"
                         "  real r = 0.5;\n",
                         {"u + (r + n)", "u * (r + n)", "u + (r + (n + n))",
                          "(r + -m) * u"},
                         f),
            "1.5 -1.0 0.5 -1.0 ");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RealOperatorOperands, AClassParameterBesideASignedOperandKeepsBothValues) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C #(real CR = 0.5, shortreal CS = 1.5);\n"
                 "endclass\n"
                 "module t;\n"
                 "  bit signed [3:0] n = -1;\n"
                 "  bit [15:0] u = 2;\n"
                 "  real s;\n"
                 "  initial begin\n"
                 "    s = u + (C#()::CR + n); $display(\"%0.2f\", s);\n"
                 "    s = u + (n + C#()::CR); $display(\"%0.2f\", s);\n"
                 "    s = C#()::CS ** 2; $display(\"%0.2f\", s);\n"
                 "    $display(\"%0d %0d\", n < C#()::CR, C#()::CR < n);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1.50\n1.50\n2.25\n1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EvalSteps, AComparisonAloneSizesTheShiftsItCompares) {
  ExpectAssignSweep("logic [3:0] a, b", "(a << 1) == 5'd16", 1,
                    [](uint64_t a, uint64_t) -> uint64_t { return a == 8; });
  ExpectAssignSweepTo("logic [7:0] y", "logic [3:0] a, b", "(a << 1) == b", 16,
                      [](uint64_t a, uint64_t b) -> uint64_t {
                        return ((a << 1U) & 0xFU) == b;
                      });
  ExpectAssignSweep("logic [3:0] a; logic [4:0] b", "(a << 1) == (b << 1)", 32,
                    [](uint64_t a, uint64_t b) -> uint64_t {
                      return (a << 1U) == ((b << 1U) & 0x1FU);
                    });
  ExpectAssignSweep("logic signed [3:0] a, b", "(a >>> 1) == b", 16,
                    [](uint64_t a, uint64_t b) -> uint64_t {
                      return ((a >> 1U) | (a & 0x8U)) == b;
                    });
}

uint64_t SignExtendedFromFourBits(uint64_t value) {
  return value >= 8 ? value | 0xF0U : value;
}

TEST(EvalSteps, ASignedOperandIsExtendedBeforeItsUnaryOperatorActs) {
  constexpr std::string_view kWide = "logic [7:0] y";
  constexpr std::string_view kSigned = "logic signed [3:0] a, b";
  ExpectAssignSweepTo(kWide, kSigned, "-a", 1, [](uint64_t a, uint64_t) {
    return (256U - SignExtendedFromFourBits(a)) & 0xFFU;
  });
  ExpectAssignSweepTo(kWide, kSigned, "+a", 1, [](uint64_t a, uint64_t) {
    return SignExtendedFromFourBits(a);
  });
  ExpectAssignSweepTo(kWide, kSigned, "~a", 1, [](uint64_t a, uint64_t) {
    return SignExtendedFromFourBits(a) ^ 0xFFU;
  });
}

}  // namespace
