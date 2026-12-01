#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_assert_control_runs.h"

using namespace delta;

namespace {

std::string AssertSource(const std::string& statement) {
  return "module t;\n"
         "  logic clk = 0;\n"
         "  int rst = 0;\n"
         "  logic in1 = 0, in2 = 0;\n"
         "  int passes = 0, fails = 0;\n"
         "  always #5 clk = ~clk;\n"
         "  property abc(a, b, c);\n"
         "    disable iff (a==2) @(posedge clk) not (b ##1 c);\n"
         "  endproperty\n" +
         statement +
         "  initial begin\n"
         "    #10 in1 = 1;\n"
         "    #10 in1 = 0; in2 = 1;\n"
         "    #10 in2 = 0; in1 = 1;\n"
         "    #8 rst = 2;\n"
         "    #2 in1 = 0; in2 = 1;\n"
         "    #8 rst = 0;\n"
         "    #2 in2 = 0;\n"
         "    #30 $finish;\n"
         "  end\n"
         "endmodule\n";
}

TEST(AssertStatementRun,
     PassAndFailStatementsFollowTheVerdictAndADisabledAttemptRunsNeither) {
  SimFixture f;
  auto* passes = RunAndFindVar(
      AssertSource("  env_prop: assert property (abc(rst, in1, in2))\n"
                   "    passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(passes, nullptr);
  EXPECT_EQ(passes->value.ToUint64(), 5u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 1u);
}

TEST(AssertStatementRun, WithoutAnElseClauseTheToolReportsTheFailure) {
  ControlRun run = RunControlled(
      AssertSource("  env_prop: assert property (abc(rst, in1, in2))\n"
                   "    ;\n"));
  EXPECT_EQ(run.out, "$finish at time 80\n");
  EXPECT_EQ(ErrorTimes(run.err), "25");
}

TEST(AssertStatementRun, ANullFailStatementLeavesTheFailureUnreported) {
  SimFixture f;
  ControlRun run = RunControlled(
      AssertSource("  env_prop: assert property (abc(rst, in1, in2))\n"
                   "    passes++; else ;\n"),
      f);
  EXPECT_EQ(run.out, "$finish at time 80\n");
  EXPECT_EQ(ErrorTimes(run.err), "");
  EXPECT_EQ(f.ctx.FindVariable("passes")->value.ToUint64(), 5u);
}

TEST(AssertStatementRun, AnImmediateAssertionMayStandInTheActionBlock) {
  SimFixture f;
  std::string out = RunCapture(
      AssertSource("  env_prop: assert property (abc(rst, in1, in2))\n"
                   "    else assert (in2 == 1)\n"
                   "      $display(\"immediate passed at %0d\", $time);\n"),
      f);
  EXPECT_EQ(out, "immediate passed at 25\n$finish at time 80\n");
}

TEST(AssertStatementRun, TheActionBlockRunsInTheReactiveRegion) {
  SimFixture f;
  auto* seen = RunAndFindVar(
      AssertSource("  int marker = 0, seen = 0;\n"
                   "  always @(posedge clk) marker = $time;\n"
                   "  reactive: assert property (@(posedge clk) 1)\n"
                   "    if (marker == $time) seen++;\n"),
      f, "seen");
  ASSERT_NE(seen, nullptr);
  EXPECT_EQ(seen->value.ToUint64(), 8u);
}

}  // namespace
