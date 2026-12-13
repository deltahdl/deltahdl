#include <gtest/gtest.h>

#include <string>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_severity_reports.h"
#include "simulator/sim_context.h"

using namespace delta;

namespace {

TEST(DisableOutermostScopeLive,
     CrossProcessDisableFlushesQueuedDeferredReport) {
  SimFixture f;
  auto* flag = RunAndFindVar(
      "module t;\n"
      "  logic a = 0;\n"
      "  logic clear = 0;\n"
      "  int flag = 0;\n"
      "  function void set_flag();\n"
      "    flag = 1;\n"
      "  endfunction\n"
      "  always @(a) begin : b2\n"
      "    assert #0 (0) else set_flag();\n"
      "  end\n"
      "  always @(clear) begin : b3\n"
      "    disable b2;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 a = 1'b1;\n"
      "    #0 clear = 1'b1;\n"
      "  end\n"
      "endmodule\n",
      f, "flag");
  ASSERT_NE(flag, nullptr);
  EXPECT_EQ(flag->value.ToUint64(), 0u);
}

TEST(DisableOutermostScopeLive, DisableFlushesEveryPendingReportOfProcess) {
  SimFixture f;
  auto* flag1 = RunAndFindVar(
      "module t;\n"
      "  logic a = 0;\n"
      "  logic clear = 0;\n"
      "  int flag1 = 0;\n"
      "  int flag2 = 0;\n"
      "  function void set_flag1();\n"
      "    flag1 = 1;\n"
      "  endfunction\n"
      "  function void set_flag2();\n"
      "    flag2 = 1;\n"
      "  endfunction\n"
      "  always @(a) begin : b2\n"
      "    assert #0 (0) else set_flag1();\n"
      "    assert #0 (0) else set_flag2();\n"
      "  end\n"
      "  always @(clear) begin : b3\n"
      "    disable b2;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 a = 1'b1;\n"
      "    #0 clear = 1'b1;\n"
      "  end\n"
      "endmodule\n",
      f, "flag1");
  ASSERT_NE(flag1, nullptr);
  EXPECT_EQ(flag1->value.ToUint64(), 0u);
  auto* flag2 = f.ctx.FindVariable("flag2");
  ASSERT_NE(flag2, nullptr);
  EXPECT_EQ(flag2->value.ToUint64(), 0u);
}

TEST(DisableOutermostScopeLive, ADisableLeavesAnotherProceduresPendingReport) {
  SimFixture f;
  auto* flag1 = RunAndFindVar(
      "module t;\n"
      "  logic a = 0;\n"
      "  logic clear = 0;\n"
      "  int flag1 = 0;\n"
      "  int flag2 = 0;\n"
      "  function void set_flag1();\n"
      "    flag1 = 1;\n"
      "  endfunction\n"
      "  function void set_flag2();\n"
      "    flag2 = 1;\n"
      "  endfunction\n"
      "  always @(a) begin : b1\n"
      "    assert #0 (0) else set_flag1();\n"
      "  end\n"
      "  always @(a) begin : b2\n"
      "    assert #0 (0) else set_flag2();\n"
      "  end\n"
      "  always @(clear) begin : b3\n"
      "    disable b2;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 a = 1'b1;\n"
      "    #0 clear = 1'b1;\n"
      "  end\n"
      "endmodule\n",
      f, "flag1");
  ASSERT_NE(flag1, nullptr);
  EXPECT_EQ(flag1->value.ToUint64(), 1u);
  auto* flag2 = f.ctx.FindVariable("flag2");
  ASSERT_NE(flag2, nullptr);
  EXPECT_EQ(flag2->value.ToUint64(), 0u);
}

TEST(DisableOutermostScopeLive, AMaturedReportIsNotFlushedByALaterDisable) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic a = 0;\n"
      "  always @(a) begin : b2\n"
      "    a1: assert #0 (0) else $display(\"a1 failed\");\n"
      "  end\n"
      "  initial #1 a = 1'b1;\n"
      "endmodule\n"
      "program p;\n"
      "  initial #1 disable t.b2;\n"
      "endprogram\n",
      f);
  EXPECT_EQ(out, "a1 failed\n");
}

TEST(DisableOutermostScopeLive, WithoutDisableDeferredReportExecutes) {
  SimFixture f;
  auto* flag = RunAndFindVar(
      "module t;\n"
      "  logic a = 0;\n"
      "  int flag = 0;\n"
      "  function void set_flag();\n"
      "    flag = 1;\n"
      "  endfunction\n"
      "  always @(a) begin : b2\n"
      "    assert #0 (0) else set_flag();\n"
      "  end\n"
      "  initial begin\n"
      "    #1 a = 1'b1;\n"
      "  end\n"
      "endmodule\n",
      f, "flag");
  ASSERT_NE(flag, nullptr);
  EXPECT_EQ(flag->value.ToUint64(), 1u);
}

TEST(DisableNonOutermostScopeLive,
     InnerBlockDisableDoesNotFlushDeferredReport) {
  SimFixture f;
  auto* flag = RunAndFindVar(
      "module t;\n"
      "  int flag = 0;\n"
      "  logic [7:0] x = 0;\n"
      "  function void set_flag();\n"
      "    flag = 1;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    begin : inner\n"
      "      assert #0 (0) else set_flag();\n"
      "      disable inner;\n"
      "    end\n"
      "    x = 8'd7;\n"
      "  end\n"
      "endmodule\n",
      f, "flag");
  ASSERT_NE(flag, nullptr);
  EXPECT_EQ(flag->value.ToUint64(), 1u);
  auto* x = f.ctx.FindVariable("x");
  ASSERT_NE(x, nullptr);
  EXPECT_EQ(x->value.ToUint64(), 7u);
}

TEST(DisableNonOutermostScopeLive, TaskDisableDoesNotFlushDeferredReport) {
  SimFixture f;
  auto* flag = RunAndFindVar(
      "module t;\n"
      "  int flag = 0;\n"
      "  logic [7:0] x = 0;\n"
      "  function void set_flag();\n"
      "    flag = 1;\n"
      "  endfunction\n"
      "  task do_check;\n"
      "    begin\n"
      "      assert #0 (0) else set_flag();\n"
      "      disable do_check;\n"
      "    end\n"
      "  endtask\n"
      "  initial begin\n"
      "    do_check;\n"
      "    x = 8'd5;\n"
      "  end\n"
      "endmodule\n",
      f, "flag");
  ASSERT_NE(flag, nullptr);
  EXPECT_EQ(flag->value.ToUint64(), 1u);
  auto* x = f.ctx.FindVariable("x");
  ASSERT_NE(x, nullptr);
  EXPECT_EQ(x->value.ToUint64(), 5u);
}

TEST(DisableOutermostScopeLive, DisableFlushesFinalDeferredReport) {
  EXPECT_EQ(ReportedMessages(
                "module t;\n"
                "  logic a = 0;\n"
                "  logic clear = 0;\n"
                "  always @(a) begin : b2\n"
                "    assert final (0) else $error(\"b2 final report\");\n"
                "  end\n"
                "  always @(clear) begin : b3\n"
                "    disable b2;\n"
                "  end\n"
                "  initial begin\n"
                "    #1 a = 1'b1;\n"
                "    #0 clear = 1'b1;\n"
                "  end\n"
                "endmodule\n"),
            "");
}

TEST(DisableOutermostScopeLive, FlushedProcedureStaysArmedForItsNextTrigger) {
  SimFixture f;
  auto* runs = RunAndFindVar(
      "module t;\n"
      "  logic a = 0;\n"
      "  logic clear = 0;\n"
      "  int flag = 0;\n"
      "  int runs = 0;\n"
      "  function void set_flag();\n"
      "    flag = 1;\n"
      "  endfunction\n"
      "  always @(a) begin : b2\n"
      "    runs = runs + 1;\n"
      "    assert #0 (runs > 1) else set_flag();\n"
      "  end\n"
      "  always @(clear) begin : b3\n"
      "    disable b2;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 a = 1'b1;\n"
      "    #0 clear = 1'b1;\n"
      "    #1 a = 1'b0;\n"
      "  end\n"
      "endmodule\n",
      f, "runs");
  ASSERT_NE(runs, nullptr);
  EXPECT_EQ(runs->value.ToUint64(), 2u);
}

TEST(DisableOutermostScopeLive, DisableFlushesDefaultErrorReport) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  logic a = 0;\n"
                             "  logic clear = 0;\n"
                             "  always @(a) begin : b2\n"
                             "    assert #0 (0);\n"
                             "  end\n"
                             "  always @(clear) begin : b3\n"
                             "    disable b2;\n"
                             "  end\n"
                             "  initial begin\n"
                             "    #1 a = 1'b1;\n"
                             "    #0 clear = 1'b1;\n"
                             "  end\n"
                             "endmodule\n"),
            "");
}

TEST(DisableNonOutermostScopeLive, InnerBlockDisableDoesNotFlushFinalReport) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  logic [7:0] x = 0;\n"
      "  initial begin\n"
      "    begin : inner\n"
      "      assert final (0) else $error(\"inner final report\");\n"
      "      disable inner;\n"
      "    end\n"
      "    x = 8'd7;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(SeverityMessages(run.reports), "ERROR: inner final report\n");
  auto* x = f.ctx.FindVariable("x");
  ASSERT_NE(x, nullptr);
  EXPECT_EQ(x->value.ToUint64(), 7u);
}

TEST(DisableSpecificAssertionLive, CancelsItsPendingReportAndProcessContinues) {
  SimFixture f;
  auto* flag = RunAndFindVar(
      "module t;\n"
      "  int flag = 0;\n"
      "  logic [7:0] x = 0;\n"
      "  function void set_flag();\n"
      "    flag = 1;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    a1: assert #0 (0) else set_flag();\n"
      "    disable a1;\n"
      "    x = 8'd9;\n"
      "  end\n"
      "endmodule\n",
      f, "flag");
  ASSERT_NE(flag, nullptr);
  EXPECT_EQ(flag->value.ToUint64(), 0u);
  auto* x = f.ctx.FindVariable("x");
  ASSERT_NE(x, nullptr);
  EXPECT_EQ(x->value.ToUint64(), 9u);
}

TEST(DisableSpecificAssertionLive, LeavesOtherAssertionsPendingReports) {
  SimFixture f;
  auto* flag1 = RunAndFindVar(
      "module t;\n"
      "  int flag1 = 0;\n"
      "  int flag2 = 0;\n"
      "  function void set_flag1();\n"
      "    flag1 = 1;\n"
      "  endfunction\n"
      "  function void set_flag2();\n"
      "    flag2 = 1;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    a1: assert #0 (0) else set_flag1();\n"
      "    a2: assert #0 (0) else set_flag2();\n"
      "    disable a1;\n"
      "  end\n"
      "endmodule\n",
      f, "flag1");
  ASSERT_NE(flag1, nullptr);
  EXPECT_EQ(flag1->value.ToUint64(), 0u);
  auto* flag2 = f.ctx.FindVariable("flag2");
  ASSERT_NE(flag2, nullptr);
  EXPECT_EQ(flag2->value.ToUint64(), 1u);
}

}  // namespace
