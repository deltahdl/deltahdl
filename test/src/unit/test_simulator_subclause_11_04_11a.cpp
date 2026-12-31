#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "builders_ast.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_eval_op.h"
#include "helpers_operand_sweep.h"
#include "parser/ast_expr.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ConditionalAmbiguousCondition, ZConditionCombinesBranchesBitwise) {
  SimFixture f;

  MakeVar4(f, "tz", 1, 0, 1);
  auto* tv = f.ctx.CreateVariable("zt", 4);
  tv->value = MakeLogic4VecVal(f.arena, 4, 0b1100);
  auto* fv = f.ctx.CreateVariable("zf", 4);
  fv->value = MakeLogic4VecVal(f.arena, 4, 0b1010);
  auto* ternary = f.arena.Create<Expr>();
  ternary->kind = ExprKind::kTernary;
  ternary->condition = MakeId(f.arena, "tz");
  ternary->true_expr = MakeId(f.arena, "zt");
  ternary->false_expr = MakeId(f.arena, "zf");
  auto result = EvalExpr(ternary, f.ctx, f.arena);

  EXPECT_EQ(result.words[0].aval, 0b1110u);
  EXPECT_EQ(result.words[0].bval, 0b0110u);
}

TEST(ConditionalAmbiguousCondition, XConditionWithEqualBranchesReturnsValue) {
  SimFixture f;

  MakeVar4(f, "tc", 1, 0, 1);
  auto* ternary = f.arena.Create<Expr>();
  ternary->kind = ExprKind::kTernary;
  ternary->condition = MakeId(f.arena, "tc");
  ternary->true_expr = MakeInt(f.arena, 5);
  ternary->false_expr = MakeInt(f.arena, 5);
  auto result = EvalExpr(ternary, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 5u);
  EXPECT_EQ(result.words[0].bval, 0u);
}

TEST(ConditionalExpressionSim, TernaryTrueBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 1 ? 8'd10 : 8'd20;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(ConditionalExpressionSim, TernaryFalseBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 0 ? 8'd10 : 8'd20;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 20u);
}

TEST(ConditionalExpressionSim, NestedTernary) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 1 ? (0 ? 8'd1 : 8'd2) : 8'd3;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(ConditionalOperatorEval, TrueConditionSelectsTrueExpression) {
  ExprFixture f;
  auto* expr = ParseExprFrom("1 ? 42 : 99", f);
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 42u);
}

TEST(ShortCircuit, TernaryTrueCondSkipsFalseBranchSideEffect) {
  SimFixture f;
  MakeVar(f, "c", 8, 1);
  MakeVar(f, "t", 8, 10);
  MakeVar(f, "se", 8, 99);
  auto result =
      EvalExpr(MakeTernary(f.arena, MakeId(f.arena, "c"), MakeId(f.arena, "t"),
                           MakeAssignExpr(f.arena, "se", 42)),
               f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 10u);
  EXPECT_EQ(f.ctx.FindVariable("se")->value.ToUint64(), 99u);
}

TEST(ShortCircuit, TernaryFalseCondSkipsTrueBranchSideEffect) {
  SimFixture f;
  MakeVar(f, "c", 8, 0);
  MakeVar(f, "se", 8, 99);
  MakeVar(f, "e", 8, 20);
  auto result = EvalExpr(
      MakeTernary(f.arena, MakeId(f.arena, "c"),
                  MakeAssignExpr(f.arena, "se", 42), MakeId(f.arena, "e")),
      f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 20u);
  EXPECT_EQ(f.ctx.FindVariable("se")->value.ToUint64(), 99u);
}

TEST(TernaryOperatorSim, TernaryVariableCondition) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int cond;\n"
      "  int result;\n"
      "  initial begin\n"
      "    cond = 5;\n"
      "    result = cond ? 42 : 99;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(TernaryOperatorSim, TernaryComparisonMax) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a, b, result;\n"
      "  initial begin\n"
      "    a = 30;\n"
      "    b = 50;\n"
      "    result = (a > b) ? a : b;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 50u);
}

TEST(TernaryOperatorSim, TernaryEqualityCondition) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a, result;\n"
      "  initial begin\n"
      "    a = 0;\n"
      "    result = (a == 0) ? 1 : 0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(TernaryOperatorSim, TernaryChainedPriorityEncoder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int sel, a, b, c, result;\n"
      "  initial begin\n"
      "    sel = 1;\n"
      "    a = 10;\n"
      "    b = 20;\n"
      "    c = 30;\n"
      "    result = (sel == 0) ? a : (sel == 1) ? b : c;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 20u);
}

TEST(TernaryOperatorSim, TernaryContinuousAssign) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic sel;\n"
      "  logic [7:0] a, b;\n"
      "  wire [7:0] y;\n"
      "  assign y = sel ? a : b;\n"
      "  initial begin\n"
      "    sel = 1;\n"
      "    a = 8'd55;\n"
      "    b = 8'd77;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();

  auto* net = f.ctx.FindNet("y");
  ASSERT_NE(net, nullptr);
  ASSERT_NE(net->resolved, nullptr);
  EXPECT_EQ(net->resolved->value.ToUint64(), 55u);
}

TEST(TernaryOperatorSim, TernaryBlockingAssign) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int x, result;\n"
      "  initial begin\n"
      "    x = 3;\n"
      "    result = (x != 0) ? 100 : 200;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 100u);
}

TEST(TernaryOperatorSim, TernaryNonblockingAssign) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] sel, result;\n"
      "  initial begin\n"
      "    sel = 0;\n"
      "    result <= sel ? 8'd11 : 8'd22;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 22u);
}

TEST(TernaryOperatorSim, TernaryBitwiseCondition) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  int result;\n"
      "  initial begin\n"
      "    a = 8'hF0;\n"
      "    b = 8'h0F;\n"
      "    result = (a & b) ? 1 : 0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(TernaryOperatorSim, TernaryLogicalOrCondition) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a, b, result;\n"
      "  initial begin\n"
      "    a = 0;\n"
      "    b = 1;\n"
      "    result = (a || b) ? 7 : 8;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 7u);
}

TEST(TernaryOperatorSim, TernaryConcatResult) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] hi, lo;\n"
      "  logic [15:0] result;\n"
      "  initial begin\n"
      "    hi = 8'hAB;\n"
      "    lo = 8'hCD;\n"
      "    result = 1 ? {hi, lo} : 16'h0000;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABCDu);
}

TEST(TernaryOperatorSim, TernaryFunctionCallBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  function int double_it(int x);\n"
      "    return x * 2;\n"
      "  endfunction\n"
      "  int sel, result;\n"
      "  initial begin\n"
      "    sel = 1;\n"
      "    result = sel ? double_it(5) : double_it(3);\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(TernaryOperatorSim, TernaryDifferentWidthOperands) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] narrow;\n"
      "  logic [7:0] wide;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    narrow = 4'hF;\n"
      "    wide = 8'hAA;\n"
      "    result = 0 ? narrow : wide;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 8u);
  EXPECT_EQ(var->value.ToUint64(), 0xAAu);
}

TEST(TernaryOperatorSim, TernarySignedOperands) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a, b, result;\n"
      "  initial begin\n"
      "    a = -5;\n"
      "    b = 10;\n"
      "    result = (a < 0) ? a : b;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  auto neg5_u32 = static_cast<uint32_t>(-5);
  EXPECT_EQ(var->value.ToUint64(), neg5_u32);
}

TEST(TernaryOperatorSim, TernaryAlwaysComb) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic sel;\n"
      "  logic [7:0] a, b, y;\n"
      "  initial begin\n"
      "    sel = 1;\n"
      "    a = 8'd33;\n"
      "    b = 8'd44;\n"
      "  end\n"
      "  always_comb begin\n"
      "    y = sel ? a : b;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 33u);
}

TEST(TernaryOperatorSim, TernaryAsFunctionArgument) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  function int add_one(int x);\n"
      "    return x + 1;\n"
      "  endfunction\n"
      "  int sel, result;\n"
      "  initial begin\n"
      "    sel = 0;\n"
      "    result = add_one(sel ? 10 : 20);\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 21u);
}

TEST(TernaryOperatorSim, TernaryArithmeticBranches) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int sel, a, b, result;\n"
      "  initial begin\n"
      "    sel = 1;\n"
      "    a = 15;\n"
      "    b = 5;\n"
      "    result = sel ? (a + b) : (a - b);\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 20u);
}

TEST(TernaryOperatorSim, TernaryUnaryNotCondition) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int sel, result;\n"
      "  initial begin\n"
      "    sel = 0;\n"
      "    result = !sel ? 77 : 88;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 77u);
}

TEST(ConditionalArraySim, DynamicArraysAndQueuesAreChosenOrMerged) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int d1[] = '{1, 2}, d2[] = '{1, 3}, r[];\n"
                       "  int q1[$] = '{7, 8, 9}, q2[$] = '{4}, rq[$];\n"
                       "  logic s = 1'bx;\n"
                       "  initial begin\n"
                       "    r = s ? d1 : d2;\n"
                       "    $display(\"%0d %0d %0d\", r.size(), r[0], r[1]);\n"
                       "    r = 1'b1 ? d1 : d2;\n"
                       "    rq = s ? q1 : q2;\n"
                       "    $display(\"%0d %0d\", r.size(), rq.size());\n"
                       "    rq = 1'b0 ? q1 : q2;\n"
                       "    $display(\"%0d %0d\", rq.size(), rq[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 1 0\n2 0\n1 4\n");
}

TEST(ConditionalArraySim, AssociativeArraysAreChosenOrEmptied) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a1[int], a2[int], a3[int], r[int];\n"
                       "  logic s = 1'bx;\n"
                       "  initial begin\n"
                       "    a1[0] = 1; a2[0] = 2; a3[0] = 1; r[5] = 9;\n"
                       "    r = s ? a1 : a2;\n"
                       "    $display(\"%0d\", r.num());\n"
                       "    r = 1'b1 ? a1 : a2;\n"
                       "    $display(\"%0d %0d\", r.num(), r[0]);\n"
                       "    r = s ? a1 : a3;\n"
                       "    $display(\"%0d %0d\", r.num(), r[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n1 1\n1 1\n");
}

TEST(ConditionalStringParameterSim,
     DISABLED_AModuleStringParameterGivenAConditionalHasItsCharacters) {
  constexpr const char* kModule =
      "module m #(parameter int N = 1);\n"
      "  localparam string A = \"a\", B = \"bb\";\n"
      "  localparam string S = N ? \"yes\" : \"no\";\n"
      "  localparam string X = {S, \"!\"};\n"
      "  localparam int L = S.len();\n"
      "  localparam bit E = S == \"yes\";\n"
      "  localparam string Y = (A == \"a\") ? {2{B}} : {A, B};\n"
      "  localparam string V = N ? A : B;\n"
      "  localparam string V2 = {V, \"!\"};\n"
      "  localparam real R = 0.0;\n"
      "  localparam string Z = N ? (R ? \"r1\" : \"r0\") : \"z\";\n"
      "  localparam string Z2 = {Z, \"!\"};\n"
      "  logic [S.len()-1:0] vec;\n"
      "  if (S == \"yes\") begin : g\n"
      "    initial #1 $display(\"G\");\n"
      "  end\n"
      "  initial $display(\"%s %0d %b %s %s %s %0d %s\", X, L, E, Y, V2,\n"
      "                   Z2, $bits(vec),\n"
      "                   S.getc(0));\n"
      "endmodule\n";
  {
    SimFixture f;
    EXPECT_EQ(
        RunCapture(std::string(kModule) + "module t; m u(); endmodule\n", f),
        "yes! 3 1 bbbb a! r0! 3 y\nG\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
  {
    SimFixture f;
    EXPECT_EQ(
        RunCapture(
            std::string(kModule) + "module t; m #(.N(0)) u(); endmodule\n", f),
        "no! 2 0 bbbb bb! z! 2 n\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(
    ConditionalStringParameterSim,
    DISABLED_AnInterfaceProgramOrGenerateStringParameterGivenAConditionalHasItsCharacters) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface I;\n"
                       "  localparam string S = 1 ? \"iy\" : \"in\";\n"
                       "  localparam string X = {S, \"!\"};\n"
                       "endinterface\n"
                       "program P;\n"
                       "  localparam string S = 0 ? \"py\" : \"pn\";\n"
                       "  localparam string X = {S, \"!\"};\n"
                       "  initial #3 $display(\"P %s\", X);\n"
                       "endprogram\n"
                       "module t;\n"
                       "  if (1) begin : g\n"
                       "    localparam string G = 1 ? \"gy\" : \"gn\";\n"
                       "    localparam string X = {G, \"!\"};\n"
                       "    initial #1 $display(\"G %s\", X);\n"
                       "  end\n"
                       "  I i(); P p();\n"
                       "  initial #2 $display(\"I %s\", i.X);\n"
                       "endmodule\n",
                       f),
            "G gy!\nI iy!\nP pn!\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalStringParameterSim,
     APackageUnitOrClassStringParameterGivenAConditionalHasItsCharacters) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "package pk;\n"
                "  localparam string PC = 1 ? \"py\" : \"pn\";\n"
                "endpackage\n"
                "localparam string US = 0 ? \"uy\" : \"un\";\n"
                "class C #(parameter int N = 0);\n"
                "  localparam string S = N ? \"cy\" : \"cn\";\n"
                "  localparam string X = {S, \"!\"};\n"
                "endclass\n"
                "module t;\n"
                "  import pk::*;\n"
                "  localparam string X1 = {pk::PC, \"!\"}, X2 = {PC, \"?\"};\n"
                "  localparam string X3 = {US, \"!\"};\n"
                "  initial $display(\"%s %s %s %s %s\", X1, X2, X3, C#(1)::X,\n"
                "                   C#()::X);\n"
                "endmodule\n",
                f),
            "py! py? un! cy! cn!\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalStringParameterSim,
     AnAmbiguousConditionOverStringParametersGivesTheirCommonValueOrEmpty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  localparam string A = \"a\", B = \"bb\";\n"
                 "  localparam string W = 1'bx ? A : B, V = 1'bx ? A : A;\n"
                 "  initial $display(\"[%s] [%s] %0d\", W, V, W.len());\n"
                 "endmodule\n",
                 f),
      "[] [a] 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalOperatorSim, AnAssignmentTakesTheArmItsConditionsChoose) {
  constexpr std::string_view kPair = "logic [3:0] a, b";
  ExpectAssignSweep(kPair, "a ? b : 4'd0", 16,
                    [](uint64_t a, uint64_t b) { return a != 0 ? b : 0; });
  ExpectAssignSweep(kPair, "a[3] ? (a[2] ? a : b) : 4'd6", 16,
                    [](uint64_t a, uint64_t b) -> uint64_t {
                      if (a < 8) return 6;
                      return a >= 12 ? a : b;
                    });
  ExpectAssignSweep(kPair, "a[3:2] == 0 ? a : a[3:2] == 1 ? b : 4'd6", 16,
                    [](uint64_t a, uint64_t b) -> uint64_t {
                      if (a < 4) return a;
                      return a < 8 ? b : 6;
                    });
}

TEST(ConditionalOperatorSim, TheConditionIsSizedByItself) {
  ExpectAssignSweepTo(
      "logic [7:0] y", "logic [3:0] a, b", "(a << 1) ? 8'd1 : 8'd0", 1,
      [](uint64_t a, uint64_t) -> uint64_t { return ((a << 1U) & 0xFU) != 0; });
}

}  // namespace
