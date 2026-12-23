#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "builders_systask.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_assert_control_runs.h"
#include "helpers_reported_error.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/scheduler.h"
#include "simulator/sva_engine_queues.h"

using namespace delta;

namespace {

TEST(SysTask, AssertOnDoesNotCrash) {
  SysTaskFixture f;
  auto* expr = MkSysCall(f.arena, "$asserton", {});
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 1u);
}

TEST(SysTask, AssertOffDoesNotCrash) {
  SysTaskFixture f;
  auto* expr = MkSysCall(f.arena, "$assertoff", {});
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 1u);
}

TEST(SysTask, AssertKillDoesNotCrash) {
  SysTaskFixture f;
  auto* expr = MkSysCall(f.arena, "$assertkill", {});
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 1u);
}

TEST(SysTask, AssertControlDoesNotCrash) {
  SysTaskFixture f;
  auto* expr = MkSysCall(f.arena, "$assertcontrol", {MkInt(f.arena, 3)});
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 1u);
}

TEST(SvaEngine, AssertOffEquivalentToControl) {
  AssertControlInvocation inv;
  ASSERT_TRUE(EquivalentAssertControlForTask("$assertoff", inv));
  EXPECT_EQ(inv.control_type, static_cast<uint32_t>(AssertControlType::kOff));
  EXPECT_EQ(inv.assertion_type, 15u);
  EXPECT_EQ(inv.directive_type, 7u);
}

TEST(SvaEngine, AssertFailOffEquivalentToControl) {
  AssertControlInvocation inv;
  ASSERT_TRUE(EquivalentAssertControlForTask("$assertfailoff", inv));
  EXPECT_EQ(inv.control_type,
            static_cast<uint32_t>(AssertControlType::kFailOff));
  EXPECT_EQ(inv.assertion_type, 31u);
}

TEST(SvaEngine, NonControlTaskHasNoEquivalent) {
  AssertControlInvocation inv;
  EXPECT_FALSE(EquivalentAssertControlForTask("$display", inv));
}

TEST(SvaEngine, ControlArgumentDefaults) {
  EXPECT_EQ(kAssertionTypeDefault, 255u);
  EXPECT_EQ(kDirectiveTypeDefault, 7u);
}

TEST(SvaEngine, StatusTaskEquivalents) {
  AssertControlInvocation inv;
  ASSERT_TRUE(EquivalentAssertControlForTask("$asserton", inv));
  EXPECT_EQ(inv.control_type, static_cast<uint32_t>(AssertControlType::kOn));
  EXPECT_EQ(inv.assertion_type, 15u);
  EXPECT_EQ(inv.directive_type, 7u);
  ASSERT_TRUE(EquivalentAssertControlForTask("$assertkill", inv));
  EXPECT_EQ(inv.control_type, static_cast<uint32_t>(AssertControlType::kKill));
  EXPECT_EQ(inv.assertion_type, 15u);
}

TEST(SvaEngine, ActionTaskEquivalents) {
  AssertControlInvocation inv;
  ASSERT_TRUE(EquivalentAssertControlForTask("$assertpasson", inv));
  EXPECT_EQ(inv.control_type,
            static_cast<uint32_t>(AssertControlType::kPassOn));
  EXPECT_EQ(inv.assertion_type, 31u);
  ASSERT_TRUE(EquivalentAssertControlForTask("$assertpassoff", inv));
  EXPECT_EQ(inv.control_type,
            static_cast<uint32_t>(AssertControlType::kPassOff));
  ASSERT_TRUE(EquivalentAssertControlForTask("$assertfailon", inv));
  EXPECT_EQ(inv.control_type,
            static_cast<uint32_t>(AssertControlType::kFailOn));
  ASSERT_TRUE(EquivalentAssertControlForTask("$assertnonvacuouson", inv));
  EXPECT_EQ(inv.control_type,
            static_cast<uint32_t>(AssertControlType::kNonvacuousOn));
  ASSERT_TRUE(EquivalentAssertControlForTask("$assertvacuousoff", inv));
  EXPECT_EQ(inv.control_type,
            static_cast<uint32_t>(AssertControlType::kVacuousOff));
}

std::string ReportedFailureTimes(const char* src) {
  return ErrorTimes(RunControlled(src).err);
}

TEST(AssertControlSim, AssertOffStopsImmediateAssertionChecking) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertoff;\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "");
}

TEST(AssertControlSim, AssertOnReenablesImmediateAssertionChecking) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertoff;\n"
                                 "    assert(0);\n"
                                 "    $asserton;\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "0");
}

TEST(AssertControlSim, AssertControlOffThenOnByControlType) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertcontrol(4);\n"
                                 "    assert(0);\n"
                                 "    $assertcontrol(3);\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "0");
}

TEST(AssertControlSim, AssertionTypeMaskExcludesSimpleImmediate) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertcontrol(4, 1, 7);\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "0");
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertcontrol(4, 255, 7);\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "");
}

TEST(AssertControlSim, DirectiveTypeMaskExcludesAssertDirective) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertcontrol(4, 255, 2);\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "0");
}

TEST(AssertControlSim, AssertKillStopsImmediateAssertionChecking) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertkill;\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "");
}

TEST(AssertControlSim,
     FailOffStopsTheDefaultErrorOfAnImmediateAssertUntilFailOn) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertfailoff;\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "");
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertfailoff;\n"
                                 "    $assertfailon;\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "0");
}

TEST(AssertControlSim, AScopeListSelectsTheAssertionsOfItsScopes) {
  EXPECT_EQ(ReportedFailureTimes("module m;\n"
                                 "endmodule\n"
                                 "module t;\n"
                                 "  m u();\n"
                                 "  initial begin\n"
                                 "    $assertoff(0, t.u);\n"
                                 "    assert(0);\n"
                                 "    $assertoff(0, t);\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "0");
}

TEST(AssertControlSim,
     ARelativeScopeInATaskCalledFromANamedBlockIsResolvedFromTheTask) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  task tk(input bit off);\n"
                                 "    if (off) $assertoff(0, tb);\n"
                                 "    else begin : tb\n"
                                 "      assert(0);\n"
                                 "    end\n"
                                 "  endtask\n"
                                 "  initial begin : blk\n"
                                 "    tk(1);\n"
                                 "  end\n"
                                 "  initial #1 tk(0);\n"
                                 "endmodule\n"),
            "");
}

TEST(AssertControlSim, ControlTypeFromLocalparam) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  localparam int OFF = 4;\n"
                                 "  initial begin\n"
                                 "    $assertcontrol(OFF);\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "");
}

TEST(AssertControlSim, ControlAndAssertionTypeFromParameters) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  parameter int OFF = 4;\n"
                                 "  parameter int ALL = 255;\n"
                                 "  initial begin\n"
                                 "    $assertcontrol(OFF, ALL, 7);\n"
                                 "    assert(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "");
}

TEST(AssertControlSim, AssertOffStopsImmediateAssume) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertoff;\n"
                                 "    assume(0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "");
}

TEST(AssertControlSim, AssertOffStopsDeferredObservedAssertion) {
  EXPECT_EQ(ReportedFailureTimes("module t;\n"
                                 "  initial begin\n"
                                 "    $assertoff;\n"
                                 "    assert #0 (0);\n"
                                 "  end\n"
                                 "endmodule\n"),
            "");
}

TEST(AssertControlSim, DirectiveMaskStopsCoverImmediate) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial begin\n"
      "    $assertcontrol(4, 255, 2);\n"
      "    cover(1);\n"
      "    cover(1);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(f.ctx.ImmediateCovers().Results().empty());
}

TEST(AssertControlSim, AssertKillAbortsAnImplicationInFlight) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic clk = 0;\n"
      "  initial repeat (20) #5 clk = ~clk;\n"
      "  bit [0:9] av = 10'b0010100000;\n"
      "  bit a, b = 0;\n"
      "  assign a = av[0];\n"
      "  always @(negedge clk) av <= av << 1;\n"
      "  int p = 0, f = 0;\n"
      "  assert property (@(posedge clk) a |=> b) p++; else f++;\n"
      "  initial begin\n"
      "    #32 $assertkill;\n"
      "    #10 $asserton;\n"
      "  end\n"
      "  initial #98 $display(\"p=%0d f=%0d\", p, f);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "p=7 f=1\n");
}

TEST(AssertControlSim, AssertKillAbortsASequenceInFlight) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic clk = 0;\n"
      "  initial repeat (20) #5 clk = ~clk;\n"
      "  bit b = 0;\n"
      "  int f = 0;\n"
      "  assert property (@(posedge clk) 1 ##1 b) else f++;\n"
      "  initial begin\n"
      "    #32 $assertkill;\n"
      "    #10 $asserton;\n"
      "  end\n"
      "  initial #98 $display(\"f=%0d\", f);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "f=7\n");
}

TEST(AssertControlSim, AssertOffLetsAnImplicationInFlightFinish) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  initial repeat (10) #5 clk = ~clk;\n"
                       "  bit a = 1, b = 0;\n"
                       "  assert property (@(posedge clk) a |-> ##2 b)\n"
                       "    else $display(\"fail %0d\", $time);\n"
                       "  initial #6 $assertoff;\n"
                       "endmodule\n",
                       f),
            "fail 25\n");
}

TEST(AssertControlSim, AssertOffLetsASequenceInFlightFinish) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  initial repeat (10) #5 clk = ~clk;\n"
                       "  bit b = 0;\n"
                       "  assert property (@(posedge clk) 1 ##2 b)\n"
                       "    else $display(\"fail %0d\", $time);\n"
                       "  initial #6 $assertoff;\n"
                       "endmodule\n",
                       f),
            "fail 25\n");
}

TEST(AssertControlSim, AssertKillAbortsAFutureSampledValueAttemptInFlight) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic clk = 0;\n"
      "  initial repeat (20) #5 clk = ~clk;\n"
      "  global clocking @(posedge clk); endclocking\n"
      "  bit b = 0;\n"
      "  int f = 0;\n"
      "  assert property (@(posedge clk) $rising_gclk(b)) else f++;\n"
      "  initial begin\n"
      "    #7 $assertkill;\n"
      "    #5 $asserton;\n"
      "  end\n"
      "  initial #98 $display(\"f=%0d\", f);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "f=8\n");
}

TEST(AssertControlSim, FailOffAndPassOffStopTheActionBlocks) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  initial begin\n"
                       "    $assertcontrol(9);\n"
                       "    assert (1) $display(\"pass1\"); "
                       "else $display(\"fail1\");\n"
                       "    assert (0) $display(\"pass1b\"); "
                       "else $display(\"fail1b\");\n"
                       "    $assertcontrol(8);\n"
                       "    $assertcontrol(7);\n"
                       "    assert (1) $display(\"pass2\"); "
                       "else $display(\"fail2\");\n"
                       "    assert (0) $display(\"pass2b\"); "
                       "else $display(\"fail2b\");\n"
                       "    $assertcontrol(6);\n"
                       "    assert (1) $display(\"pass3\"); "
                       "else $display(\"fail3\");\n"
                       "    assert (0) $display(\"pass4\"); "
                       "else $display(\"fail4\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "pass1\nfail2b\npass3\nfail4\n");
}

TEST(AssertControlSim, TheAssertionTypeSelectsTheAssertionsControlled) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic a = 0;\n"
                       "  always #1 clk = ~clk;\n"
                       "  a1: assert property (@(posedge clk) a) "
                       "else $display(\"cfail %0d\", $time);\n"
                       "  initial begin\n"
                       "    @(negedge clk);\n"
                       "    $assertcontrol(4, 2);\n"
                       "    assert (0) else $display(\"ifail\");\n"
                       "    @(negedge clk);\n"
                       "    $assertcontrol(4, 1);\n"
                       "    @(negedge clk);\n"
                       "    $assertcontrol(3);\n"
                       "    @(negedge clk);\n"
                       "    $finish(0);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "cfail 1\ncfail 3\ncfail 7\n");
}

TEST(AssertControlSim, ANamedAssertionInTheListIsControlledAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic a = 0;\n"
                       "  always #1 clk = ~clk;\n"
                       "  ax: assert property (@(posedge clk) a) "
                       "else $display(\"xfail %0d\", $time);\n"
                       "  ay: assert property (@(posedge clk) a) "
                       "else $display(\"yfail %0d\", $time);\n"
                       "  initial begin\n"
                       "    $assertoff(0, ay);\n"
                       "    @(negedge clk);\n"
                       "    $assertkill(0, ax);\n"
                       "    @(negedge clk);\n"
                       "    $asserton(0, ax);\n"
                       "    @(negedge clk);\n"
                       "    $asserton(0, ay);\n"
                       "    @(negedge clk);\n"
                       "    $finish(0);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "xfail 1\nxfail 5\nxfail 7\nyfail 7\n");
}

TEST(AssertControlSim, APassActionControlOfANamedAssertionLeavesTheOthers) {
  EXPECT_EQ(ControlledOutput("module t;\n"
                             "  logic clk = 0;\n"
                             "  logic a = 1;\n"
                             "  int nx = 0;\n"
                             "  int ny = 0;\n"
                             "  always #1 clk = ~clk;\n"
                             "  ax: assert property (@(posedge clk) a) "
                             "nx = nx + 1;\n"
                             "  ay: assert property (@(posedge clk) a) "
                             "ny = ny + 1;\n"
                             "  initial begin\n"
                             "    $assertpassoff(0, ay);\n"
                             "    @(negedge clk);\n"
                             "    $assertpasson(0, ay);\n"
                             "    @(negedge clk);\n"
                             "    $display(\"%0d %0d\", nx, ny);\n"
                             "    $finish(0);\n"
                             "  end\n"
                             "endmodule\n"),
            "2 1\n");
}

TEST(AssertControlSim, AnOffDeferredAssertionRunsNoPassStatementUntilOn) {
  EXPECT_EQ(ControlledOutput("module t;\n"
                             "  initial begin\n"
                             "    $assertoff;\n"
                             "    assert #0 (1) $display(\"observed off\");\n"
                             "    assert final (1) $display(\"final off\");\n"
                             "    #1 $asserton;\n"
                             "    assert #0 (1) $display(\"observed on\");\n"
                             "    assert final (1) $display(\"final on\");\n"
                             "  end\n"
                             "endmodule\n"),
            "observed on\nfinal on\n");
}

TEST(AssertControlSim, ALockedAssertionIsUnaffectedUntilUnlocked) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic a = 0;\n"
                       "  always #1 clk = ~clk;\n"
                       "  a1: assert property (@(posedge clk) a) "
                       "else $display(\"a1 %0d\", $time);\n"
                       "  a2: assert property (@(posedge clk) a) "
                       "else $display(\"a2 %0d\", $time);\n"
                       "  initial begin\n"
                       "    $assertcontrol(1, 31, 7, 0, a1);\n"
                       "    $assertoff;\n"
                       "    @(negedge clk);\n"
                       "    $assertcontrol(2, 31, 7, 0, a1);\n"
                       "    $assertoff;\n"
                       "    @(negedge clk);\n"
                       "    $asserton;\n"
                       "    @(negedge clk);\n"
                       "    $finish(0);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "a1 1\na1 5\na2 5\n");
}

TEST(AssertControlSim, AKillOfAnotherTypeLeavesAFutureAttemptAndAViolation) {
  SimFixture f;
  auto* fails = RunAndFindVar(
      "module t;\n"
      "  logic clk = 0, g = 0, b = 0; int f = 0;\n"
      "  global clocking @(posedge g); endclocking\n"
      "  assert property (@(posedge clk) $rising_gclk(b)) else f++;\n"
      "  initial begin\n"
      "    #5 clk = 1;\n"
      "    #1 unique if (b) f = 0;\n"
      "    $assertcontrol(5, 2);\n"
      "    #4 g = 1;\n"
      "    #5 $finish(0);\n"
      "  end\n"
      "endmodule\n",
      f, "f");
  ASSERT_NE(fails, nullptr);
  EXPECT_EQ(fails->value.ToUint64(), 1u);
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(), "unique if: no condition matched", 7, "12.4.2.1"));
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
