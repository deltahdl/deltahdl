#include <gtest/gtest.h>

#include <string>

#include "builders_ast.h"
#include "fixture_simulator.h"
#include "helpers_scheduler.h"
#include "helpers_stmt_exec.h"
#include "parser/ast_stmt.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(IntraAssignTimingSimulation, BlockingIntraDelayCapturesRhsBeforeDelay) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    b = 8'd10;\n"
      "    a = #5 b;\n"
      "  end\n"
      "  initial begin\n"
      "    #2 b = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 10u);
}

TEST(IntraAssignTimingSimulation, BlockingIntraDelayPostponesWrite) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'd0;\n"
      "    b = 8'd44;\n"
      "    a = #5 b;\n"
      "    c = a;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 44}, {"c", 44}});
}

TEST(IntraAssignTimingSimulation, NbaIntraAssignDelay) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    b = 8'd42;\n"
      "    a <= #5 b;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(IntraAssignTimingSimulation, NbaIntraDelayDoesNotBlock) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    b = 8'd10;\n"
      "    a <= #5 b;\n"
      "    c = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 10}, {"c", 99}});
}

TEST(IntraAssignTimingSimulation, NbaIntraAssignDelayCapturesRhs) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    b = 8'd10;\n"
      "    a <= #5 b;\n"
      "  end\n"
      "  initial begin\n"
      "    #2 b = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 10u);
}

TEST(IntraAssignTimingSimulation, BlockingIntraAssignEventCapturesRhs) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd10;\n"
      "    a = @(posedge clk) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #2 b = 8'd99;\n"
      "    #3 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 10u);
}

TEST(IntraAssignTimingSimulation, BlockingIntraAssignEventBlocks) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd20;\n"
      "    a = @(posedge clk) b;\n"
      "    c = 8'd77;\n"
      "  end\n"
      "  initial #5 clk = 1;\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 20}, {"c", 77}});
}

TEST(IntraAssignTimingSimulation, NbaIntraAssignEventCapturesRhs) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd30;\n"
      "    a <= @(posedge clk) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #2 b = 8'd99;\n"
      "    #3 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 30u);
}

TEST(IntraAssignTimingSimulation, NbaIntraAssignEventDoesNotBlock) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd15;\n"
      "    a <= @(posedge clk) b;\n"
      "    c = 8'd88;\n"
      "  end\n"
      "  initial #5 clk = 1;\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 15}, {"c", 88}});
}

TEST(IntraAssignTimingSimulation, BlockingRepeatEventWaitsNTimes) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd50;\n"
      "    a = repeat(3) @(posedge clk) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #5 clk = 1; #5 clk = 0;\n"
      "    #5 clk = 1; #5 clk = 0;\n"
      "    #5 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 50u);
}

TEST(IntraAssignTimingSimulation, BlockingRepeatEventCapturesRhs) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd25;\n"
      "    a = repeat(2) @(posedge clk) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 b = 8'd99;\n"
      "    #4 clk = 1; #5 clk = 0;\n"
      "    #5 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 25u);
}

TEST(IntraAssignTimingSimulation, NbaRepeatEventWaitsNTimes) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd60;\n"
      "    a <= repeat(2) @(posedge clk) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #5 clk = 1; #5 clk = 0;\n"
      "    #5 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 60u);
}

TEST(IntraAssignTimingSimulation, NbaRepeatEventDoesNotBlock) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd40;\n"
      "    a <= repeat(2) @(posedge clk) b;\n"
      "    c = 8'd55;\n"
      "  end\n"
      "  initial begin\n"
      "    #5 clk = 1; #5 clk = 0;\n"
      "    #5 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 40}, {"c", 55}});
}

TEST(IntraAssignTimingSimulation, BlockingRepeatBareSignalCountsTransitions) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  int num;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    a = 8'd0;\n"
      "    num = 4;\n"
      "    b = 8'd55;\n"
      "    a = repeat(num) @(clk) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #5 clk = 1;\n"
      "    #5 clk = 0;\n"
      "    #5 clk = 1;\n"
      "    #5 clk = 0;\n"
      "    #5 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 55u);
}

TEST(IntraAssignTimingSimulation, RepeatCountEvaluatedOnce) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  int n;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    n = 2;\n"
      "    b = 8'd33;\n"
      "    a = repeat(n) @(posedge clk) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 n = 100;\n"
      "    #4 clk = 1; #5 clk = 0;\n"
      "    #5 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 33u);
}

TEST(IntraAssignTimingSimulation, RepeatCountZeroBypasses) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd70;\n"
      "    a = repeat(0) @(posedge clk) b;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 70u);
}

TEST(IntraAssignTimingSimulation, RepeatCountNegativeBypasses) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  int n;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    n = -3;\n"
      "    b = 8'd80;\n"
      "    a = repeat(n) @(posedge clk) b;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 80u);
}

TEST(IntraAssignTimingSimulation,
     RepeatCountUnsignedNegativeBitPatternDoesNotBypass) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b, u;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    a = 8'd0;\n"
      "    u = -3;\n"
      "    b = 8'd80;\n"
      "    a = repeat(u) @(posedge clk) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #5 clk = 1; #5 clk = 0;\n"
      "    #5 clk = 1; #5 clk = 0;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 0u);
}

TEST(IntraAssignTimingSimulation, RepeatCountUnknownBypasses) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd90;\n"
      "    a = repeat(1'bx) @(posedge clk) b;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 90u);
}

TEST(IntraAssignTimingSimulation, RepeatCountHighZBypasses) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd17;\n"
      "    a = repeat(1'bz) @(posedge clk) b;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 17u);
}

TEST(IntraAssignTimingSimulation, RepeatCountsOrEdgesSeparatelyAtSameTime) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic phi1, phi2;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    phi1 = 0; phi2 = 1;\n"
      "    a = 8'd0;\n"
      "    b = 8'd44;\n"
      "    a = repeat(2) @(posedge phi1 or negedge phi2) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #5 phi1 = 1;\n"
      "    phi2 = 0;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 44u);
}

TEST(IntraAssignTimingSimulation, RepeatCountsAcrossOrListOverTime) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic x, y;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    x = 0; y = 0;\n"
      "    a = 8'd0;\n"
      "    b = 8'd66;\n"
      "    a = repeat(2) @(posedge x or posedge y) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #5 x = 1;\n"
      "    #5 y = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 66u);
}

TEST(IntraAssignTimingSimulation, NbaRepeatCountZeroBypasses) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    a = 8'd0;\n"
      "    b = 8'd70;\n"
      "    a <= repeat(0) @(posedge clk) b;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 70u);
}

TEST(IntraAssignTimingSimulation, NbaRepeatCountNegativeBypasses) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  int n;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    n = -3;\n"
      "    a = 8'd0;\n"
      "    b = 8'd80;\n"
      "    a <= repeat(n) @(posedge clk) b;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 80u);
}

TEST(IntraAssignTimingSimulation, NbaRepeatCountUnknownBypasses) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    a = 8'd0;\n"
      "    b = 8'd90;\n"
      "    a <= repeat(1'bx) @(posedge clk) b;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 90u);
}

TEST(IntraAssignTimingSimulation, NbaRepeatCountHighZBypasses) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    a = 8'd0;\n"
      "    b = 8'd17;\n"
      "    a <= repeat(1'bz) @(posedge clk) b;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 17u);
}

TEST(IntraAssignTimingSimulation, NbaRepeatEventCapturesRhs) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    b = 8'd25;\n"
      "    a <= repeat(2) @(posedge clk) b;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 b = 8'd99;\n"
      "    #4 clk = 1; #5 clk = 0;\n"
      "    #5 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 25u);
}

TEST(IntraAssignTimingSimulation, RepeatCountsAnOperandThatIsASelect) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; logic [1:0] v = 0; int a, b = 7;\n"
                       "  initial repeat (4) #5 v[0] = ~v[0];\n"
                       "  initial begin\n"
                       "    a = repeat (2) @(posedge v[0]) b;\n"
                       "    $display(\"a=%0d %0t\", a, $time);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "a=7 15\n");
}

TEST(IntraAssignTimingSimulation, RepeatCountsEdgesAnotherProcessWatches) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; logic clk = 0; int n, a, b = 3;\n"
                       "  initial repeat (6) #5 clk = ~clk;\n"
                       "  always @(negedge clk) n++;\n"
                       "  initial begin\n"
                       "    #1 a = repeat (2) @(posedge clk) b;\n"
                       "    $display(\"a=%0d %0t\", a, $time);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "a=3 15\n");
}

TEST(IntraAssignTimingSimulation, ANegativeNonblockingDelayNeverUpdates) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; int d; logic [7:0] x; int arr[2];\n"
                       "  int src[2] = '{3, 4}; int cpy[2];\n"
                       "  initial begin\n"
                       "    #5 d = -1;\n"
                       "    x <= #(d) 8'd99;\n"
                       "    arr <= #(d) {1, 2};\n"
                       "    cpy <= #(d) src;\n"
                       "  end\n"
                       "  initial #10 $display(\"x=%h arr=%0d cpy=%0d\", x, "
                       "arr[0], cpy[0]);\n"
                       "endmodule\n",
                       f),
            "x=xx arr=0 cpy=0\n");
}

TEST(IntraAssignTimingSimulation, ForkedIntraAssignmentDelaysSwapValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] a, b;\n"
                       "  initial begin\n"
                       "    a = 1;\n"
                       "    b = 2;\n"
                       "    fork\n"
                       "      a = #5 b;\n"
                       "      b = #5 a;\n"
                       "    join\n"
                       "    $display(\"%0d %0d %0t\", a, b, $time);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 1 5\n");
}

TEST(IntraAssignTimingSimulation, ForkedIntraAssignmentEventsShiftValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic [7:0] a = 1, b = 2, c = 3;\n"
                       "  initial begin\n"
                       "    fork\n"
                       "      a = @(posedge clk) b;\n"
                       "      b = @(posedge clk) c;\n"
                       "    join\n"
                       "    $display(\"%0d %0d %0t\", a, b, $time);\n"
                       "  end\n"
                       "  initial #5 clk = 1;\n"
                       "endmodule\n",
                       f),
            "2 3 5\n");
}

TEST(IntraAssignTimingSimulation, RepeatCountsEitherEdgeOfAnEdgeEvent) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic p = 0;\n"
                       "  logic [7:0] a = 0, d = 7;\n"
                       "  initial a <= repeat (3) @(edge p) d;\n"
                       "  initial begin\n"
                       "    #1 p = 1;\n"
                       "    #1 p = 0;\n"
                       "    #1 $display(\"%0d\", a);\n"
                       "    p = 1;\n"
                       "    #1 $display(\"%0d\", a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n7\n");
}

TEST(IntraAssignTimingSimulation, ANegativeNonblockingDelayLeavesAMemberArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { int a [3]; } s_t;\n"
                 "  s_t st;\n"
                 "  int d;\n"
                 "  int r [3];\n"
                 "  initial begin\n"
                 "    st.a = '{1, 2, 3}; r = '{4, 5, 6};\n"
                 "    #5 d = -1;\n"
                 "    st.a <= #(d) r;\n"
                 "  end\n"
                 "  initial #10 $display(\"%0d %0d\", st.a[0], st.a[2]);\n"
                 "endmodule\n",
                 f),
      "1 3\n");
}

TEST(IntraAssignTimingSimulation,
     AnEventDelayedNonblockingAssignOutsideAnyProcessWaitsForItsEvent) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic go = 0;\n"
      "  int v = 0;\n"
      "  int early = 0;\n"
      "  initial begin #1 early = v; go = 1; end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  EventExpr change;
  change.signal = MakeId(f.arena, "go");
  auto* assign = MakeBlockAssign(f.arena, "v", 5);
  assign->kind = StmtKind::kNonblockingAssign;
  assign->events.push_back(change);
  f.ctx.SetCurrentProcess(nullptr);
  RunStmt(assign, f.ctx, f.arena);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("early")->value.ToUint64(), 0u);
  EXPECT_EQ(f.ctx.FindVariable("v")->value.ToUint64(), 5u);
}

TEST(IntraAssignTimingSimulation,
     AnEventDelayedNonblockingAssignWaitsForItsOwnInstancesEvent) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module leaf #(int T = 1);\n"
                 "  logic go = 0;\n"
                 "  int early, v, w;\n"
                 "  initial begin\n"
                 "    v <= @(go) T + 4;\n"
                 "    w <= repeat (2) @(go) T + 5;\n"
                 "  end\n"
                 "  initial begin\n"
                 "    #T early = v;\n"
                 "    go = 1;\n"
                 "    #1 $display(\"%0d: %0d %0d %0d\", T, early, v, w);\n"
                 "    go = 0;\n"
                 "    #1 $display(\"%0d: %0d %0d\", T, v, w);\n"
                 "  end\n"
                 "endmodule\n"
                 "module t;\n"
                 "  leaf #(1) a();\n"
                 "  leaf #(5) b();\n"
                 "endmodule\n",
                 f),
      "1: 0 5 0\n1: 5 6\n5: 0 9 0\n5: 9 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(IntraAssignTimingSimulation,
     AnEventDelayedNonblockingAssignFindsAnEventOfItsBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int v, w;\n"
                       "  if (1) begin : g\n"
                       "    logic go = 0;\n"
                       "    initial v <= @(posedge go) 7;\n"
                       "    initial #1 go = 1;\n"
                       "  end\n"
                       "  initial begin : b\n"
                       "    static logic go = 0;\n"
                       "    w <= @(posedge go) 8;\n"
                       "    #2 go = 1;\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 #0 $display(\"%0d %0d\", v, w);\n"
                       "    #1 $display(\"%0d %0d\", v, w);\n"
                       "    #1 $display(\"%0d %0d\", v, w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0\n7 0\n7 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(IntraAssignTimingSimulation,
     AnEventDelayedNonblockingAssignInAMethodWaitsOnItsObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  logic clk = 0;\n"
                       "  bit en;\n"
                       "  int y;\n"
                       "  task run(int d);\n"
                       "    y <= @(posedge clk iff en) d;\n"
                       "  endtask\n"
                       "endclass\n"
                       "module t;\n"
                       "  C c = new;\n"
                       "  initial begin\n"
                       "    c.run(9);\n"
                       "    #1 c.clk = 1;\n"
                       "    #1 $display(\"%0d\", c.y);\n"
                       "    c.clk = 0;\n"
                       "    c.en = 1;\n"
                       "    #1 c.clk = 1;\n"
                       "    #1 $display(\"%0d\", c.y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(IntraAssignTimingSimulation, AChangeOfAMemberEndsTheWaitOfAnAssignment) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
module t;
  struct packed {logic f, g;} s = 2'b00;
  int b = 5, n, r, d;
  initial begin n = @(s.g) b; $display("n %0d at %0t", n, $time); end
  initial begin r = repeat (2) @(posedge s.g) b; $display("r %0d at %0t", r, $time); end
  initial d <= @(negedge s.g) b;
  always @(d) $display("d %0d at %0t", d, $time);
  initial begin
    #1 b = 6;
    #1 s.f = 1;
    #1 s.g = 1;
    #1 s.g = 0;
    #1 s.g = 1;
  end
endmodule
)",
                       f),
            "n 5 at 3\nd 5 at 4\nr 5 at 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
