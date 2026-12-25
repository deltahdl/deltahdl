#include <gtest/gtest.h>

#include <sstream>
#include <string>

#include "fixture_simulator.h"
#include "helpers_assert_control_runs.h"
#include "helpers_captured_output.h"
#include "helpers_severity_reports.h"
#include "simulator/cover_results.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ImmediateAssertSim, AssertTrueExecutesPassAction) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert(1) x = 8'd42;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(ImmediateAssertSim, AssertFalseExecutesFailAction) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert(0) x = 8'd42; else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(ImmediateAssertSim, AssertTrueSkipsFailAction) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert(1) x = 8'd42; else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(ImmediateAssertSim, AssertTrueWithNoActionsCompletes) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd5;\n"
      "    assert(1);\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 5u);
}

TEST(ImmediateAssertSim, AssertFalseElseOnlyExecutesFail) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert(0) else x = 8'd77;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 77u);
}

TEST(ImmediateAssertSim, AssertWithBeginEndBlock) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert(1) begin x = 8'd88; end\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 88u);
}

TEST(ImmediateAssertSim, MultipleAssertionsSequential) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert(1) x = 8'd10;\n"
      "    assert(1) x = x + 8'd5;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 15u);
}

TEST(ImmediateAssertSim, AssertNonzeroValueSucceeds) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert(42) x = 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ImmediateAssertSim, AssertConditionFromVariable) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x, flag;\n"
      "  initial begin\n"
      "    x = 8'd5;\n"
      "    flag = 8'd0;\n"
      "    assert(x == 8'd5) flag = 8'd1; else flag = 8'd2;\n"
      "  end\n"
      "endmodule\n",
      f, "flag");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ImmediateAssertSim, AssertTrueWithoutElseReportsNoError) {
  ControlRun run = RunControlled(
      "module t;\n"
      "  initial begin\n"
      "    assert(1);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(run.err, "");
}

TEST(ImmediateAssertSim, AssertFalseWithElseNoDefaultError) {
  SimFixture f;
  ControlRun run = RunControlled(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert(0) else x = 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f);

  EXPECT_EQ(run.err, "");
  auto* var = f.ctx.FindVariable("x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ImmediateAssertSim, AssumeTrueExecutesPassAction) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assume(1) x = 8'd50;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 50u);
}

TEST(ImmediateAssertSim, AssumeFalseExecutesFailAction) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assume(0) x = 8'd50; else x = 8'd60;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 60u);
}

TEST(ImmediateAssertSim, CoverTrueExecutesPassAction) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    cover(1) x = 8'd70;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 70u);
}

TEST(ImmediateAssertSim, CoverFalseSkipsPassAction) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd5;\n"
      "    cover(0) x = 8'd70;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 5u);
}

TEST(ImmediateAssertSim, CoverFalseNoDefaultError) {
  ControlRun run = RunControlled(
      "module t;\n"
      "  initial begin\n"
      "    cover(0);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(run.err, "");
}

TEST(ImmediateAssertSim, CoverTrueWithNoActionsCompletes) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd3;\n"
      "    cover(1);\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 3u);
}

TEST(ImmediateAssertSim, AssertXValueIsFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic v;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    v = 1'bx;\n"
      "    assert(v) x = 8'd11; else x = 8'd22;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 22u);
}

TEST(ImmediateAssertSim, AssertZValueIsFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic v;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    v = 1'bz;\n"
      "    assert(v) x = 8'd33; else x = 8'd44;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 44u);
}

TEST(ImmediateAssertSim, EachCoverCountsItsOwnEvaluationsAndSuccesses) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial begin\n"
      "    cover(1);\n"
      "    cover(0);\n"
      "    cover(1);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  const auto& results = f.ctx.ImmediateCovers().Results();
  ASSERT_EQ(results.size(), 3u);
  EXPECT_EQ(results[0].line, 3u);
  EXPECT_EQ(results[0].evaluated, 1u);
  EXPECT_EQ(results[0].succeeded, 1u);
  EXPECT_EQ(results[1].line, 4u);
  EXPECT_EQ(results[1].evaluated, 1u);
  EXPECT_EQ(results[1].succeeded, 0u);
  EXPECT_EQ(results[2].line, 5u);
  EXPECT_EQ(results[2].evaluated, 1u);
  EXPECT_EQ(results[2].succeeded, 1u);
}

TEST(ImmediateAssertSim, TheDefaultErrorIsPrintedAsAnErrorSeverityReport) {
  ControlRun run = RunControlled(
      "module t;\n"
      "  initial assert(0);\n"
      "endmodule\n");
  EXPECT_EQ(run.err, "[0] ERROR t (<test>:2): Assertion failed.\n");
}

TEST(ImmediateAssertSim, AssumeFailureDrivesSameMachineryAsAssert) {
  ControlRun run = RunControlled(
      "module t;\n"
      "  initial begin\n"
      "    assume(0);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(run.err, "[0] ERROR t (<test>:3): Assertion failed.\n");
}

TEST(ImmediateAssertSim, SeverityTaskSameMessageInPassAction) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial assert(1) $error(\"oops\");\n"
                             "endmodule\n"),
            "ERROR: oops\n");
}

TEST(ImmediateAssertSim, SeverityTaskSameMessageInFailAction) {
  EXPECT_EQ(ReportedMessages(
                "module t;\n"
                "  initial assert(0) $info(\"ok\"); else $error(\"oops\");\n"
                "endmodule\n"),
            "ERROR: oops\n");
}

TEST(ImmediateAssertSim, FailureTimeRecordableInActionBlock) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [63:0] fail_time;\n"
      "  initial begin\n"
      "    fail_time = 64'd0;\n"
      "    #10 assert(0) else fail_time = $time;\n"
      "  end\n"
      "endmodule\n",
      f, "fail_time");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(ImmediateAssertSim, ControlledByAssertionControlSystemTask) {
  SimFixture off;
  auto* xo = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    $assertoff;\n"
      "    assert(0) else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      off, "x");
  ASSERT_NE(xo, nullptr);
  EXPECT_EQ(xo->value.ToUint64(), 0u);

  SimFixture on;
  auto* xn = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    $assertoff;\n"
      "    $asserton;\n"
      "    assert(0) else x = 8'd99;\n"
      "  end\n"
      "endmodule\n",
      on, "x");
  ASSERT_NE(xn, nullptr);
  EXPECT_EQ(xn->value.ToUint64(), 99u);
}

TEST(ImmediateAssertSim, MultipleSeverityTasksInActionBlockBothRun) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert(0) else begin\n"
      "      $error(\"first\");\n"
      "      x = 8'd55;\n"
      "      $warning(\"second\");\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f);
  auto* var = f.ctx.FindVariable("x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 55u);
  EXPECT_EQ(SeverityMessages(run.reports), "ERROR: first\nWARNING: second\n");
}

TEST(ImmediateAssertSim, FailActionTriggersEventUnblockingProcess) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    #1 assert(0) else -> ev;\n"
      "  end\n"
      "  always @(ev) x = 8'd42;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(ImmediateAssertSim, AssertConditionFromFunctionCall) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  logic [7:0] flag;\n"
      "  function logic is_hi(input logic [7:0] v);\n"
      "    is_hi = (v > 8'd4);\n"
      "  endfunction\n"
      "  initial begin\n"
      "    x = 8'd3;\n"
      "    flag = 8'd0;\n"
      "    assert(is_hi(x)) flag = 8'd1; else flag = 8'd2;\n"
      "  end\n"
      "endmodule\n",
      f, "flag");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(ImmediateAssertSim, DelayedSeverityTaskPrintsTheRecordedFailureTime) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  time fail_time;\n"
      "  initial begin\n"
      "    #10 assert (0) else begin\n"
      "      fail_time = $time;\n"
      "      #5 $info(\"assert failed at time %0t\", fail_time);\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find(": assert failed at time 10\n"), std::string::npos);
  EXPECT_EQ(out.find("assert failed at time  "), std::string::npos);
  EXPECT_EQ(out.rfind("[15]", 0), 0u);
}

TEST(ImmediateAssertSim, CoverResultsAreReportedPerStatementAtEndOfSimulation) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int i;\n"
      "  initial begin\n"
      "    for (i = 0; i < 3; i = i + 1) begin\n"
      "      cover (i < 3);\n"
      "      never: cover (i > 3);\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  std::ostringstream report;
  ReportImmediateCoverResults(f.ctx.ImmediateCovers(), report);
  EXPECT_EQ(report.str(),
            "cover t (line 5): evaluated 3, succeeded 3\n"
            "cover t.never (line 6): evaluated 3, succeeded 0\n");
}

TEST(ImmediateAssertSim, EachInstanceCountsTheCoversOfItsOwn) {
  SimFixture f;
  RunCapture(
      "module c #(parameter int N = 0)();\n"
      "  initial repeat (N) cover (N == 2);\n"
      "endmodule\n"
      "module t;\n"
      "  c #(2) a();\n"
      "  c #(3) b();\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  std::ostringstream report;
  ReportImmediateCoverResults(f.ctx.ImmediateCovers(), report);
  EXPECT_EQ(report.str(),
            "cover t.a (line 2): evaluated 2, succeeded 2\n"
            "cover t.b (line 2): evaluated 3, succeeded 0\n");
}

TEST(ImmediateAssertSim, CoverPropertyIsNotAnImmediateCoverResult) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic clk = 1'b0;\n"
      "  cover property (@(posedge clk) clk);\n"
      "  initial begin\n"
      "    #5 clk = 1;\n"
      "    #5 clk = 0;\n"
      "    #5 clk = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(f.ctx.ImmediateCovers().Results().empty());
}

TEST(ImmediateAssertSim,
     ALabelNamesTheScopeItsActionBlockDisplaysWithPercentM) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module m;\n"
                "  bit z = 0;\n"
                "  logic q;\n"
                "  task t();\n"
                "    lt: assume (1) $display(\"%m\");\n"
                "  endtask\n"
                "  function void fn();\n"
                "    lf: cover (1) $display(\"%m\");\n"
                "  endfunction\n"
                "  for (genvar g = 0; g < 1; g++) begin : gb\n"
                "    initial #2 lg: assert (1) $display(\"%m\");\n"
                "  end\n"
                "  always_comb begin\n"
                "    q = z;\n"
                "    if ($time == 0) begin\n"
                "      lac: assert (!q) $display(\"%m\");\n"
                "    end\n"
                "  end\n"
                "  initial begin\n"
                "    a1: assert (1) $display(\"%m\"); else $display(\"bad\");\n"
                "    a2: assert (0) $display(\"bad\"); else $display(\"%m\");\n"
                "    u1: assume (1) $display(\"%m\");\n"
                "    u2: assume (0) $display(\"bad\"); else $display(\"%m\");\n"
                "    c1: cover (1) $display(\"%m\");\n"
                "    begin : nb\n"
                "      a3: assert (1) $display(\"%m\");\n"
                "    end\n"
                "    assert (1) $display(\"%m\");\n"
                "    t();\n"
                "    fn();\n"
                "  end\n"
                "endmodule\n",
                f),
            "m.a1\nm.a2\nm.u1\nm.u2\nm.c1\nm.nb.a3\nm\nm.t.lt\nm.fn.lf\nm.lac\n"
            "m.gb[0].lg\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImmediateAssertSim, TheDefaultErrorOfALabelledFailureNamesItsScope) {
  SimFixture f;
  CaptureStderr();
  RunCapture(
      "module m;\n"
      "  initial begin\n"
      "    a4: assert (0);\n"
      "    u4: assume (0);\n"
      "    assert (0);\n"
      "    begin : nb\n"
      "      a5: assert (0);\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f);
  std::string err = GetCapturedStderr();
  EXPECT_NE(err.find("ERROR m.a4 ("), std::string::npos);
  EXPECT_NE(err.find("ERROR m.u4 ("), std::string::npos);
  EXPECT_NE(err.find("ERROR m ("), std::string::npos);
  EXPECT_NE(err.find("ERROR m.nb.a5 ("), std::string::npos);
}

}  // namespace
