#include <gtest/gtest.h>

#include <cstdint>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_operand_sweep.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ConditionalStatementSim, IfTrueTakesThenBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    if (1) x = 8'd42;\n"
      "    else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(ConditionalStatementSim, IfFalseTakesElseBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    if (0) x = 8'd42;\n"
      "    else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(ConditionalStatementSim, IfFalseNoElse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd10;\n"
      "    if (0) x = 8'd42;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(ConditionalStatementSim, IfNonzeroIsTruthy) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    if (8'd255) x = 8'd1;\n"
      "    else x = 8'd0;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ConditionalStatementSim, NestedIfBothLevels) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    if (1) begin\n"
      "      if (1) x = 8'd77;\n"
      "      else x = 8'd88;\n"
      "    end else begin\n"
      "      x = 8'd99;\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 77u);
}

TEST(ConditionalStatementSim, NestedIfOuterTrueInnerFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    if (1) begin\n"
      "      if (0) x = 8'd77;\n"
      "      else x = 8'd88;\n"
      "    end else begin\n"
      "      x = 8'd99;\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 88u);
}

TEST(ConditionalStatementSim, IfInsideForLoop) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] count;\n"
      "  initial begin\n"
      "    count = 8'd0;\n"
      "    for (int i = 0; i < 5; i = i + 1) begin\n"
      "      if (i > 2) count = count + 8'd1;\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(ConditionalStatementSim, SequentialIfStatements) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    if (1) x = x + 8'd1;\n"
      "    if (1) x = x + 8'd2;\n"
      "    if (0) x = x + 8'd4;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 3u);
}

TEST(ConditionalStatementSim, IfConditionZIsFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic cond;\n"
      "  initial begin\n"
      "    cond = 1'bz;\n"
      "    x = 8'd10;\n"
      "    if (cond) x = 8'd42;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(ConditionalStatementSim, IfConditionXIsFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic cond;\n"
      "  initial begin\n"
      "    cond = 1'bx;\n"
      "    x = 8'd10;\n"
      "    if (cond) x = 8'd42;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(ConditionalStatementSim, IfConditionXTakesElse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic cond;\n"
      "  initial begin\n"
      "    cond = 1'bx;\n"
      "    if (cond) x = 8'd42;\n"
      "    else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(ConditionalStatementSim, IfConditionZTakesElse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic cond;\n"
      "  initial begin\n"
      "    cond = 1'bz;\n"
      "    if (cond) x = 8'd42;\n"
      "    else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(ConditionalStatementSim, IfConditionPartiallyKnownNonzeroIsTrue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic [1:0] cond;\n"
      "  initial begin\n"
      "    cond = 2'b1z;\n"
      "    if (cond) x = 8'd42;\n"
      "    else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(ConditionalStatementSim, IfElseNonblockingAssign) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    if (1) x <= 8'd55;\n"
      "    else x <= 8'd66;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 55u);
}

TEST(ConditionalStatementSim, IfConditionAllXMultiBitIsFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic [3:0] cond;\n"
      "  initial begin\n"
      "    cond = 4'bxxxx;\n"
      "    x = 8'd10;\n"
      "    if (cond) x = 8'd42;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(ConditionalStatementSim, IfConditionAllZMultiBitIsFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic [3:0] cond;\n"
      "  initial begin\n"
      "    cond = 4'bzzzz;\n"
      "    x = 8'd10;\n"
      "    if (cond) x = 8'd42;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(ConditionalStatementSim, IfTrueNullThenBranchNoEffect) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd10;\n"
      "    if (1) ;\n"
      "    else x = 8'd42;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(ConditionalStatementSim, BothBranchesNullNoEffect) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd10;\n"
      "    if (1) ;\n"
      "    else ;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(ConditionalStatementSim, TripleAndPredicateTrueTakesThenBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic a, b;\n"
      "  initial begin\n"
      "    a = 1; b = 1; x = 8'd0;\n"
      "    if (a &&& b) x = 8'd42;\n"
      "    else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(ConditionalStatementSim, TripleAndPredicateFalseTakesElseBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic a, b;\n"
      "  initial begin\n"
      "    a = 1; b = 0; x = 8'd0;\n"
      "    if (a &&& b) x = 8'd42;\n"
      "    else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(ConditionalStatementSim, MatchesPredicateTrueTakesThenBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x, y;\n"
      "  initial begin\n"
      "    x = 8'd7; y = 8'd0;\n"
      "    if (x matches 8'd7) y = 8'd42;\n"
      "    else y = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(ConditionalStatementSim, MatchesPredicateFalseTakesElseBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x, y;\n"
      "  initial begin\n"
      "    x = 8'd7; y = 8'd0;\n"
      "    if (x matches 8'd3) y = 8'd42;\n"
      "    else y = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(ConditionalStatementSim, DanglingElseBindsInnerIfAtRuntime) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic a, b;\n"
      "  initial begin\n"
      "    a = 1; b = 0; x = 8'd9;\n"
      "    if (a)\n"
      "      if (b) x = 8'd1;\n"
      "      else x = 8'd2;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(ConditionalStatementSim, DanglingElseInnerBindingLeavesOuterElseless) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic a, b;\n"
      "  initial begin\n"
      "    a = 0; b = 1; x = 8'd9;\n"
      "    if (a)\n"
      "      if (b) x = 8'd1;\n"
      "      else x = 8'd2;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 9u);
}

TEST(ConditionalStatementSim, BeginEndForcesElseOntoOuterIfAtRuntime) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic a, b;\n"
      "  initial begin\n"
      "    a = 0; b = 1; x = 8'd9;\n"
      "    if (a) begin\n"
      "      if (b) x = 8'd1;\n"
      "    end\n"
      "    else x = 8'd2;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(ConditionalStatementSim, WideConditionInAFunctionReadsEveryWord) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int r;\n"
      "  function automatic int f(logic [127:0] v);\n"
      "    if (v) return 1;\n"
      "    return 0;\n"
      "  endfunction\n"
      "  initial r = f(128'h1 << 100);\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ConditionalStatementSim, NegativeZeroRealConditionIsFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  real r = -0.0;\n"
      "  int n = 0;\n"
      "  initial begin\n"
      "    if (r) n += 1;\n"
      "    while (r) begin n += 10; break; end\n"
      "    if (r + 0.5) n += 100;\n"
      "  end\n"
      "endmodule\n",
      f, "n");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 100u);
}

TEST(ConditionalStatementSim, TheIfElseDecidesInEveryKindOfProcedure) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package q;\n"
                 "  function automatic int pick(int v);\n"
                 "    if (v) return 1; else return 2;\n"
                 "  endfunction\n"
                 "endpackage\n"
                 "class C;\n"
                 "  function int pick(logic [3:0] v);\n"
                 "    if (v) return 3; else return 4;\n"
                 "  endfunction\n"
                 "endclass\n"
                 "interface I;\n"
                 "  logic [1:0] v = 2'bx0;\n"
                 "  initial #1 if (v) $display(\"I then\"); else $display(\"I "
                 "else\");\n"
                 "endinterface\n"
                 "program p;\n"
                 "  real r = 0.25;\n"
                 "  initial #2 if (r) $display(\"P then\"); else $display(\"P "
                 "else\");\n"
                 "endprogram\n"
                 "module t;\n"
                 "  I u();\n"
                 "  p pp();\n"
                 "  task automatic show(logic v);\n"
                 "    if (v) $display(\"T then\"); else $display(\"T else\");\n"
                 "  endtask\n"
                 "  initial begin\n"
                 "    C c;\n"
                 "    c = new;\n"
                 "    $display(\"%0d %0d %0d %0d\", q::pick(0), q::pick(-1), "
                 "c.pick(4'bz000),\n"
                 "             c.pick(4'b0100));\n"
                 "    show(1'bz);\n"
                 "    show(1'b1);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 1 4 3\nT else\nT then\nI else\nP then\n");
}

TEST(ConditionalStatementSim, TheConditionIsSizedByItself) {
  ExpectInputSweep(
      "  logic [3:0] a;\n"
      "  logic [7:0] y;\n"
      "  always_comb if (a << 1) y = 1; else y = 0;\n",
      "a", 16, [](uint64_t a) -> uint64_t { return ((a << 1U) & 0xFU) != 0; });
}

}  // namespace
