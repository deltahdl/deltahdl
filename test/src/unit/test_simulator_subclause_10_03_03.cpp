#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/net.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(AssignmentDelaySim, SingleDelayDefersAssignment) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  wire [7:0] y;\n"
      "  assign #10 y = 8'hAB;\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 10u);
}

TEST(AssignmentDelaySim, ParameterValuedDelayDefersAssignment) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  parameter D = 10;\n"
      "  wire [7:0] y;\n"
      "  assign #D y = 8'hAB;\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 10u);
}

TEST(AssignmentDelaySim, LocalparamValuedDelayDefersAssignment) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  localparam D = 7;\n"
      "  wire [7:0] y;\n"
      "  assign #D y = 8'h5C;\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x5Cu);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 7u);
}

TEST(AssignmentDelaySim, RiseFallDelayUsesRiseForZeroToOne) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  wire y;\n"
      "  assign #(5, 10) y = 1'b1;\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 5u);
}

TEST(AssignmentDelaySim, RiseFallDelayUsesFallForOneToZero) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic src;\n"
      "  wire y;\n"
      "  assign #(5, 10) y = src;\n"
      "  initial begin\n"
      "    src = 1'b1;\n"
      "    #20 src = 1'b0;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);

  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 30u);
}

TEST(AssignmentDelaySim, ThreeDelayTurnoff) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic src;\n"
      "  wire y;\n"
      "  assign #(5, 10, 15) y = src;\n"
      "  initial begin\n"
      "    src = 1'b1;\n"
      "    #20 src = 1'bz;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();

  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 35u);
}

TEST(AssignmentDelaySim, NoDelayAssignsImmediately) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  wire [7:0] y;\n"
      "  assign y = 8'd99;\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 0u);
}

TEST(AssignmentDelaySim, TwoDelayVectorXToKnownUsesRise) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  wire [7:0] y;\n"
      "  assign #(20, 5) y = 8'hFF;\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xFFu);

  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 20u);
}

TEST(AssignmentDelaySim, VectorNonzeroToNonzeroUsesRise) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  wire [7:0] y;\n"
      "  assign #(20, 5) y = src;\n"
      "  initial begin\n"
      "    src = 8'hFF;\n"
      "    #50 src = 8'h01;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x01u);

  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 70u);
}

TEST(AssignmentDelaySim, VectorNonzeroToZeroUsesFall) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  wire [7:0] y;\n"
      "  assign #(20, 5) y = src;\n"
      "  initial begin\n"
      "    src = 8'hFF;\n"
      "    #50 src = 8'h00;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);

  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 55u);
}

TEST(AssignmentDelaySim, WideVectorNonzeroAboveTheFirstWordToZeroUsesFall) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [127:0] src;\n"
      "  wire [127:0] y;\n"
      "  assign #(20, 5) y = src;\n"
      "  initial begin\n"
      "    src = 128'h1 << 100;\n"
      "    #50 src = '0;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);

  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 55u);
}

TEST(AssignmentDelaySim, VectorTransitionToZUsesTurnoff) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  wire [7:0] y;\n"
      "  assign #(20, 5, 8) y = src;\n"
      "  initial begin\n"
      "    src = 8'hFF;\n"
      "    #50 src = 8'hzz;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 58u);
}

TEST(AssignmentDelaySim, NetDeclSingleDelayApplied) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  wire #10 w = 1'b1;\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 10u);
}

TEST(AssignmentDelaySim, VectorNetDeclDelayWholeVector) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  wire [7:0] #5 w = 8'hAB;\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 5u);
}

TEST(AssignmentDelaySim, VectorNetDeclMultiDelayUsesFallForNonzeroToZero) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  wire [7:0] #(20, 5) w = src;\n"
      "  initial begin\n"
      "    src = 8'hFF;\n"
      "    #50 src = 8'h00;\n"
      "  end\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 55u);
}

TEST(AssignmentDelaySim, ANetDelaySettlesAVectorWholeWhenItsBitsDisagree) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [1:0] src;\n"
      "  wire [1:0] #(2, 4) w;\n"
      "  assign w = src;\n"
      "  initial begin\n"
      "    src = 2'b01;\n"
      "    #50 src = 2'b10;\n"
      "  end\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 52u);
}

TEST(AssignmentDelaySim, ADeclarationAssignmentSettlesTheSameVectorWhole) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [1:0] src;\n"
      "  wire [1:0] #(2, 4) w = src;\n"
      "  initial begin\n"
      "    src = 2'b01;\n"
      "    #50 src = 2'b10;\n"
      "  end\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 52u);
}

TEST(AssignmentDelaySim, ANetDelayUsesTheFallingDelayForNonzeroToZero) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [1:0] src;\n"
      "  wire [1:0] #(2, 4) w;\n"
      "  assign w = src;\n"
      "  initial begin\n"
      "    src = 2'b11;\n"
      "    #50 src = 2'b00;\n"
      "  end\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 54u);
}

TEST(AssignmentDelaySim, SingleDelayAppliedToNettypeNet) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  nettype logic nt;\n"
      "  nt n;\n"
      "  assign #10 n = 1'b1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* net = f.ctx.FindNet("n");
  ASSERT_NE(net, nullptr);
  ASSERT_TRUE(net->is_user_nettype);
  ASSERT_NE(net->resolved, nullptr);
  EXPECT_EQ(net->resolved->value.ToUint64(), 1u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 10u);
}

TEST(AssignmentDelaySim, InertialDelayCancelsPending) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic src;\n"
      "  wire y;\n"
      "  assign #10 y = src;\n"
      "  initial begin\n"
      "    src = 1'b1;\n"
      "    #5 src = 1'b0;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 15u);
}

TEST(AssignmentDelaySim, InertialReturnToCurrentValueSchedulesNoEvent) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic src;\n"
      "  wire y;\n"
      "  assign #10 y = src;\n"
      "  initial begin\n"
      "    src = 1'b0;\n"
      "    #20 src = 1'b1;\n"
      "    #5 src = 1'b0;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 25u);
}

TEST(AssignmentDelaySim, InertialDelayNoIntermediateGlitch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic src;\n"
      "  wire y;\n"
      "  logic [7:0] count;\n"
      "  assign #10 y = src;\n"
      "  initial begin\n"
      "    count = 0;\n"
      "    src = 1'b1;\n"
      "    #5 src = 1'b0;\n"
      "    #20 count = count;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(AssignmentDelaySim, TwoOperandsChangingInOneStepStillWaitTheDelay) {
  SimFixture f;
  auto* y_mid = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  logic [7:0] b;\n"
      "  wire [7:0] y;\n"
      "  logic [7:0] y_mid;\n"
      "  logic [7:0] y_late;\n"
      "  assign #6 y = a & b;\n"
      "  initial begin\n"
      "    a = 8'hF0;\n"
      "    b = 8'hCC;\n"
      "    #9;\n"
      "    a = 8'h3C;\n"
      "    b = 8'h7A;\n"
      "    #2 y_mid = y;\n"
      "    #7 y_late = y;\n"
      "  end\n"
      "endmodule\n",
      f, "y_mid");
  ASSERT_NE(y_mid, nullptr);
  auto* y_late = f.ctx.FindVariable("y_late");
  ASSERT_NE(y_late, nullptr);
  EXPECT_EQ(y_mid->value.ToUint64(), 0xC0u);
  EXPECT_EQ(y_late->value.ToUint64(), 0x38u);
}

TEST(AssignmentDelaySim, ThreeOperandsChangingInOneStepCommitOnce) {
  SimFixture f;
  auto* y_early = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  logic [7:0] b;\n"
      "  logic [7:0] c;\n"
      "  wire [7:0] y;\n"
      "  logic [7:0] changes;\n"
      "  logic [7:0] y_early;\n"
      "  logic [7:0] y_mid;\n"
      "  logic [7:0] y_late;\n"
      "  logic [7:0] changes_mid;\n"
      "  logic [7:0] changes_late;\n"
      "  assign #6 y = a & b & c;\n"
      "  always @(y) changes = changes + 1;\n"
      "  initial begin\n"
      "    changes = 0;\n"
      "    a = 8'hF0;\n"
      "    b = 8'hCC;\n"
      "    c = 8'hAA;\n"
      "    #9;\n"
      "    a = 8'h6E;\n"
      "    b = 8'h7C;\n"
      "    c = 8'hE7;\n"
      "    #2 y_early = y;\n"
      "    #3;\n"
      "    y_mid = y;\n"
      "    changes_mid = changes;\n"
      "    #4 y_late = y;\n"
      "    #7 changes_late = changes;\n"
      "  end\n"
      "endmodule\n",
      f, "y_early");
  ASSERT_NE(y_early, nullptr);
  auto* y_mid = f.ctx.FindVariable("y_mid");
  ASSERT_NE(y_mid, nullptr);
  auto* y_late = f.ctx.FindVariable("y_late");
  ASSERT_NE(y_late, nullptr);
  auto* changes_mid = f.ctx.FindVariable("changes_mid");
  ASSERT_NE(changes_mid, nullptr);
  auto* changes_late = f.ctx.FindVariable("changes_late");
  ASSERT_NE(changes_late, nullptr);
  EXPECT_EQ(y_early->value.ToUint64(), 0x80u);
  EXPECT_EQ(y_mid->value.ToUint64(), 0x80u);
  EXPECT_EQ(y_late->value.ToUint64(), 0x64u);
  EXPECT_EQ(changes_late->value.ToUint64() - changes_mid->value.ToUint64(), 1u);
}

TEST(AssignmentDelaySim, SelectOffTheLowEndFallsOnTheBitsThatLand) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] src;\n"
      "  tri [7:0] a;\n"
      "  assign #(2, 3) a[1 -: 4] = src;\n"
      "  initial begin\n"
      "    src = 4'b1111;\n"
      "    #20 src = 4'b0011;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "zzzzzz00");
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 23u);
}

TEST(AssignmentDelaySim, OneBitDrivenWindowTakesTheScalarTransitionTable) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [1:0] s;\n"
      "  tri [7:0] b;\n"
      "  assign #(2, 3) b[0 -: 2] = s;\n"
      "  initial s = 2'b01;\n"
      "endmodule\n",
      f, "b");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "zzzzzzz0");
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 3u);
}

TEST(AssignmentDelaySim, ANetDelayDelaysAnOutputPortDriver) {
  const char* src =
      "module c(output logic o);\n"
      "  initial begin o = 1'b0; #1 o = 1'b1; end\n"
      "endmodule\n"
      "module t;\n"
      "  wire #10 x;\n"
      "  logic r5, r12;\n"
      "  c u(.o(x));\n"
      "  initial begin #5 r5 = (x === 1'b1); #7 r12 = (x === 1'b1); end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "r5"), 0u);
  EXPECT_EQ(RunAndGet(src, "r12"), 1u);
}

TEST(AssignmentDelaySim, NetDelayAppliesToDriverOfSelect) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic a = 0;\n"
      "  wire [1:0] #10 w;\n"
      "  assign w[0] = a;\n"
      "  initial #1 a = 1;\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64() & 1u, 1u);
  EXPECT_EQ(f.scheduler.CurrentTime().ticks, 11u);
}

TEST(AssignmentDelaySim, ConcatenationTargetSettlesTogether) {
  const char* src =
      "module t;\n"
      "  wire [3:0] a, b; wire p, q;\n"
      "  logic [7:0] r = 8'h01; logic [1:0] s = 2'b01;\n"
      "  assign #(5, 10) {a, b} = r;\n"
      "  assign #(5, 10) {p, q} = s;\n"
      "  logic [7:0] v; logic [1:0] w;\n"
      "  initial begin\n"
      "    #20 begin r = 8'h10; s = 2'b10; end\n"
      "    #6 begin v = {a, b}; w = {p, q}; end\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "v"), 0x10u);
  EXPECT_EQ(RunAndGet(src, "w"), 2u);
}

TEST(AssignmentDelaySim,
     ADeclarationAssignmentDelayLeavesAnotherAssignUndelayed) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a = 0, b = 0;\n"
                       "  wor #10 w = a;\n"
                       "  assign w = b;\n"
                       "  initial begin\n"
                       "    #20 b = 1;\n"
                       "    #1 $display(\"%0t %b\", $time, w);\n"
                       "    #10 b = 0; a = 1;\n"
                       "    #1 $display(\"%0t %b\", $time, w);\n"
                       "    #10 $display(\"%0t %b\", $time, w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "21 1\n32 0\n42 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentDelaySim, ADeclarationAssignmentDelayLeavesAGateUndelayed) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a = 0, b = 0;\n"
                       "  wor #10 w = a;\n"
                       "  buf #3 g (w, b);\n"
                       "  initial begin\n"
                       "    #20 b = 1;\n"
                       "    #2 $display(\"%0t %b\", $time, w);\n"
                       "    #1 $display(\"%0t %b\", $time, w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "22 0\n23 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentDelaySim, ANetDelayDelaysEveryContinuousAssignmentToTheNet) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a = 0, b = 0;\n"
                       "  wor #10 w;\n"
                       "  assign w = a;\n"
                       "  assign w = b;\n"
                       "  initial begin\n"
                       "    #20 b = 1;\n"
                       "    #9 $display(\"%0t %b\", $time, w);\n"
                       "    #2 $display(\"%0t %b\", $time, w);\n"
                       "    b = 0;\n"
                       "    #9 $display(\"%0t %b\", $time, w);\n"
                       "    #2 $display(\"%0t %b\", $time, w);\n"
                       "    a = 1;\n"
                       "    #9 $display(\"%0t %b\", $time, w);\n"
                       "    #2 $display(\"%0t %b\", $time, w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "29 0\n31 1\n40 1\n42 0\n51 0\n53 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentDelaySim, ARhsValueEqualToThePendingOneKeepsThePendingEvent) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a = 0, b = 0;\n"
                       "  wire w;\n"
                       "  assign #5 w = a | b;\n"
                       "  initial begin\n"
                       "    #10 a = 1;\n"
                       "    #2 b = 1; a = 0;\n"
                       "    #2 $display(\"%0t %b\", $time, w);\n"
                       "    #1 $display(\"%0t %b\", $time, w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "14 0\n15 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentDelaySim, ADelayedDriverOfAGenerateBlockIsUnknownUntilItDrives) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "wire a, b;\n"
                 "assign #7 a = 1;\n"
                 "buf #7 (b, 1'b1);\n"
                 "for (genvar i = 0; i < 2; i++) begin : g\n"
                 "  wire a, b;\n"
                 "  wire [1:0] c;\n"
                 "  assign #(i + 2) a = 1;\n"
                 "  buf #(i + 2) (b, 1'b1);\n"
                 "  assign #(i + 2) c[i] = 1;\n"
                 "end\n"
                 "initial begin\n"
                 "  #1 $display(\"%b %b %b %b %b %b %b %b\", a, b, g[0].a,\n"
                 "              g[0].b, g[0].c, g[1].a, g[1].b,\n"
                 "              g[1].c);\n"
                 "  #4 $display(\"%b %b %b %b %b %b %b %b\", a, b, g[0].a,\n"
                 "              g[0].b, g[0].c, g[1].a, g[1].b,\n"
                 "              g[1].c);\n"
                 "end\n"
                 "endmodule\n",
                 f),
      "x x x x zx x x xz\nx x 1 1 z1 1 1 1z\n");
}

std::string ChangesUnderADelay(const std::string& target) {
  const std::string kSource =
      "module top;\n"
      "  reg a;\n"
      "  logic v;\n"
      "  logic [1:0] w;\n"
      "  struct packed {logic [1:0] f; logic g;} s;\n"
      "  wire [1:0] n;\n"
      "  assign #5 " +
      target +
      " = a;\n"
      "  always @(v or w or s or n) $display(\"%0t %b\", $time, " +
      target +
      ");\n"
      "  initial begin a = 1; #10 a = 0; #1 a = 1'bx; #2 a = 0; end\n"
      "endmodule\n";
  SimFixture f;
  std::string printed = RunCapture(kSource, f);
  EXPECT_FALSE(f.diag.HasErrors());
  return printed;
}

TEST(AssignmentDelaySim, ADelayedAssignmentKnowsTheValueItsTargetHolds) {
  const std::string kDelayedFromTheLastChange = "5 1\n18 0\n";
  EXPECT_EQ(ChangesUnderADelay("v"), kDelayedFromTheLastChange);
  EXPECT_EQ(ChangesUnderADelay("n[1]"), kDelayedFromTheLastChange);
  EXPECT_EQ(ChangesUnderADelay("w[0]"), kDelayedFromTheLastChange);
  EXPECT_EQ(ChangesUnderADelay("w[1:1]"), kDelayedFromTheLastChange);
  EXPECT_EQ(ChangesUnderADelay("s.g"), kDelayedFromTheLastChange);
  EXPECT_EQ(ChangesUnderADelay("s.f[1]"), kDelayedFromTheLastChange);
}

TEST(AssignmentDelaySim, AnArrayMemberWaitsForTheDelayOfItsLastChange) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  reg a = 0;\n"
          "  struct {logic f [1:0];} s;\n"
          "  assign #5 s.f = '{a, 1'b1};\n"
          "  always @(s.f[1] or s.f[0])\n"
          "    $display(\"%0t %b%b\", $time, s.f[1], s.f[0]);\n"
          "  initial begin #20 a = 1; #20 a = 0; #2 a = 1; #2 a = 0; end\n"
          "endmodule\n",
          f),
      "5 01\n25 11\n49 01\n");
}

struct PulsesToAPathOutput {
  std::string delay;
  std::string specify;
  std::string stimulus;
};

std::string PathOutputChanges(const PulsesToAPathOutput& run) {
  SimFixture f;
  std::string printed = RunCapture(
      "module top(inout wire a, en, output wire y);\n"
      "  reg r = 0, e = 0;\n"
      "  assign a = r;\n"
      "  assign en = e;\n"
      "  assign #" +
          run.delay +
          " y = a;\n"
          "  specify\n    " +
          run.specify +
          "\n  endspecify\n"
          "  always @(y) if ($time >= 10)\n"
          "    $display(\"%0t %b\", $time, y);\n"
          "  initial begin " +
          run.stimulus +
          " end\n"
          "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  return printed;
}

TEST(AssignmentDelaySim, APulseUnderTheDelayStaysOffAnInactivePathsOutput) {
  const std::string kStimulus =
      "#20 r = 1; #2 r = 0; #20 r = 1; #20 r = 0; #6 r = 1;";
  EXPECT_EQ(PathOutputChanges({.delay = "5",
                               .specify = "if (en) (a => y) = 3;",
                               .stimulus = kStimulus}),
            "47 1\n67 0\n73 1\n");
}

TEST(AssignmentDelaySim, APulseUnderTheDelayStaysOffAShorterPathsOutput) {
  const std::string kStimulus =
      "#20 r = 1; #4 r = 0; #20 r = 1; #20 r = 0; #6 r = 1;";
  EXPECT_EQ(
      PathOutputChanges(
          {.delay = "5", .specify = "(a => y) = 3;", .stimulus = kStimulus}),
      "49 1\n69 0\n75 1\n");
}

TEST(AssignmentDelaySim, APulseOverTheDelayIsLeftToALongerPathsLimits) {
  const std::string kStimulus = "#20 r = 1; #1 r = 0; #20 r = 1; #3 r = 0;";
  EXPECT_EQ(
      PathOutputChanges(
          {.delay = "2", .specify = "(a => y) = 6;", .stimulus = kStimulus}),
      "");
  EXPECT_EQ(
      PathOutputChanges({.delay = "2",
                         .specify = "specparam PATHPULSE$ = (0); (a => y) = 6;",
                         .stimulus = kStimulus}),
      "47 1\n50 0\n");
}

}  // namespace
