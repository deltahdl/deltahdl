#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_severity_reports.h"
#include "simulator/sim_context.h"

using namespace delta;

namespace {

TEST(AssertionStatementSim, DeferredAssertHash0) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  function void set_x_44; x = 8'd44; endfunction\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    assert #0 (1) set_x_44();\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 44u);
}

TEST(DeferredAssertionReporting, ObservedDefaultErrorReportIsDeferred) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial begin\n"
                             "    assert #0 (0);\n"
                             "    $error(\"later\");\n"
                             "  end\n"
                             "endmodule\n"),
            "ERROR: later\nERROR: Assertion failed.\n");
}

TEST(DeferredAssertionReporting, FinalDefaultErrorReportIsDeferred) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial begin\n"
                             "    assert final (0);\n"
                             "    $error(\"later\");\n"
                             "  end\n"
                             "endmodule\n"),
            "ERROR: later\nERROR: Assertion failed.\n");
}

TEST(DeferredAssertionReporting, DeferredAssumeDefaultErrorReportIsDeferred) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial begin\n"
                             "    assume #0 (0);\n"
                             "    $error(\"later\");\n"
                             "  end\n"
                             "endmodule\n"),
            "ERROR: later\nERROR: Assertion failed.\n");
}

TEST(DeferredAssertionReporting, FinalReportRunsAfterObservedReport) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial begin\n"
                             "    assert final (0) else $error(\"final\");\n"
                             "    assert #0 (0) else $error(\"observed\");\n"
                             "  end\n"
                             "endmodule\n"),
            "ERROR: observed\nERROR: final\n");
}

TEST(DeferredAssertionReporting, DeferredCoverActionIsPendingReport) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int hits = 0;\n"
      "  function void bump; hits = hits + 1; endfunction\n"
      "  initial begin\n"
      "    cover #0 (1) bump();\n"
      "    hits = 5;\n"
      "  end\n"
      "endmodule\n",
      f, "hits");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 6u);
}

TEST(DeferredAssertionReporting, FinalPassActionDeferredToPostponed) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial begin\n"
                             "    assert final (1) $info(\"final pass\");\n"
                             "    $error(\"inline\");\n"
                             "  end\n"
                             "endmodule\n"),
            "ERROR: inline\nINFO: final pass\n");
}

TEST(DeferredAssertionReporting, FinalCoverActionDeferredToPostponed) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial begin\n"
                             "    cover final (1) $warning(\"covered late\");\n"
                             "    $error(\"inline\");\n"
                             "  end\n"
                             "endmodule\n"),
            "ERROR: inline\nWARNING: covered late\n");
}

TEST(DeferredAssertionReporting, PassingDeferredAssertProducesNoReport) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial assert #0 (1);\n"
                             "endmodule\n"),
            "");
}

TEST(DeferredAssertionReporting,
     ReactiveRegionWriteReexecutesAnObservedDeferredAssertion) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int a = 1;\n"
      "  task automatic note(input string s); $display(\"%s\", s); endtask\n"
      "  function void set_a_1; a = 1; endfunction\n"
      "  always_comb begin\n"
      "    assert #0 (a == 1) note(\"observed: a is 1\");\n"
      "    else note(\"observed: a is not 1\");\n"
      "    assert final (a == 1) note(\"final: a is 1\");\n"
      "    else note(\"final: a is not 1\");\n"
      "  end\n"
      "  initial begin\n"
      "    #1 a = 2;\n"
      "    cover #0 (1) set_a_1();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "observed: a is 1\nfinal: a is 1\n"
            "observed: a is not 1\nobserved: a is 1\nfinal: a is 1\n");
}

TEST(DeferredAssertionReporting, DeferredDefaultErrorNamesTheAssertionsScope) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  initial begin : b1\n"
      "    a1: assert #0 (0);\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_EQ(run.reports.size(), 1u);
  EXPECT_EQ(run.reports[0].severity, "ERROR");
  EXPECT_EQ(run.reports[0].scope, "t.b1.a1");
  EXPECT_EQ(run.reports[0].line, 3u);
}

TEST(DeferredAssertionReporting,
     DeferredDefaultErrorInASubroutineNamesTheSubroutine) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  function void fn();\n"
      "    a1: assert #0 (0);\n"
      "  endfunction\n"
      "  initial begin : b1\n"
      "    fn();\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_EQ(run.reports.size(), 1u);
  EXPECT_EQ(run.reports[0].severity, "ERROR");
  EXPECT_EQ(run.reports[0].scope, "t.fn.a1");
  EXPECT_EQ(run.reports[0].line, 3u);
}

const char kShow[] =
    "  task automatic show(input string s, input int x);\n"
    "    $display(\"%s v=%0d\", s, x);\n"
    "  endtask\n"
    "  task automatic note(input string s); $display(\"%s\", s); endtask\n";

std::string InInitial(const std::string& stmts) {
  return std::string("module t;\n  int v, c = 1;\n") + kShow +
         "  initial begin\n" + stmts + "  end\nendmodule\n";
}

TEST(DeferredAssertionReporting,
     AnAssumeFinalPassActionRunsInThePostponedRegion) {
  SimFixture f;
  ReportedRun run =
      RunReported(InInitial("    v = 1;\n"
                            "    assume final (v == 1) show(\"pass\", v);\n"
                            "    v = 5;\n"
                            "    $display(\"active done\");\n"),
                  f);
  EXPECT_EQ(run.out, "active done\npass v=1\n");
  EXPECT_EQ(SeverityMessages(run.reports), "");
}

TEST(DeferredAssertionReporting, AnAssumeFailActionIsAPendingReport) {
  SimFixture f;
  ReportedRun run = RunReported(
      InInitial("    v = 1;\n"
                "    assume final (v == 2) else show(\"final\", v);\n"
                "    assume #0 (v == 2) else show(\"observed\", v);\n"
                "    v = 5;\n"
                "    $display(\"active done\");\n"),
      f);
  EXPECT_EQ(run.out, "active done\nobserved v=1\nfinal v=1\n");
  EXPECT_EQ(SeverityMessages(run.reports), "");
}

TEST(DeferredAssertionReporting, AnAssumeFinalDefaultErrorReportIsDeferred) {
  EXPECT_EQ(ReportedMessages(InInitial("    assume final (0);\n"
                                       "    $warning(\"later\");\n")),
            "WARNING: later\nERROR: Assertion failed.\n");
}

TEST(DeferredAssertionReporting, AFailWithOnlyAPassStatementQueuesTheError) {
  for (const char* form :
       {"assert #0", "assert final", "assume #0", "assume final"}) {
    SimFixture f;
    ReportedRun run = RunReported(InInitial(std::string("    ") + form +
                                            " (0) note(\"pass ran\");\n"
                                            "    $warning(\"later\");\n"),
                                  f);
    EXPECT_EQ(run.out, "[0] WARNING t (<test>:9): later\n") << form;
    EXPECT_EQ(SeverityMessages(run.reports),
              "WARNING: later\nERROR: Assertion failed.\n")
        << form;
  }
}

TEST(DeferredAssertionReporting, APassWithNoStatementQueuesNothing) {
  for (const char* stmt :
       {"assert final (1);", "assume #0 (1);", "assume final (1);"}) {
    SimFixture f;
    ReportedRun run =
        RunReported(InInitial(std::string("    ") + stmt + "\n"), f);
    EXPECT_EQ(run.out, "") << stmt;
    EXPECT_EQ(SeverityMessages(run.reports), "") << stmt;
  }
}

TEST(DeferredAssertionReporting, ADeferredCoverWithNoStatementStillCounts) {
  SimFixture f;
  EXPECT_EQ(RunCapture(InInitial("    c0: cover #0 (1);\n"
                                 "    c1: cover final (1);\n"),
                       f),
            "");
  const auto& results = f.ctx.ImmediateCovers().Results();
  ASSERT_EQ(results.size(), 2u);
  for (const auto& r : results) {
    EXPECT_EQ(r.evaluated, 1u) << r.scope;
    EXPECT_EQ(r.succeeded, 1u) << r.scope;
  }
}

TEST(DeferredAssertionReporting, APassOfAnElseOnlyAssertionQueuesNothing) {
  for (const char* form : {"assert final", "assume #0", "assume final"}) {
    SimFixture f;
    ReportedRun run =
        RunReported(InInitial(std::string("    ") + form +
                              " (c == 1) else note(\"fail ran\");\n"),
                    f);
    EXPECT_EQ(run.out, "") << form;
    EXPECT_EQ(SeverityMessages(run.reports), "") << form;
  }
}

TEST(DeferredAssertionReporting,
     AnObservedReportRunsAfterTheNbaAndInactiveWork) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic x = 0;\n"
                       "  task automatic note(input string s); "
                       "$display(\"%s\", s); endtask\n"
                       "  always @(x) $display(\"nba update seen\");\n"
                       "  initial begin\n"
                       "    assert final (1) note(\"final report\");\n"
                       "    assert #0 (1) note(\"observed report\");\n"
                       "    x <= 1;\n"
                       "  end\n"
                       "  initial #0 $display(\"inactive\");\n"
                       "endmodule\n",
                       f),
            "inactive\nnba update seen\nobserved report\nfinal report\n");
}

TEST(DeferredAssertionReporting, AnElseWithANullStatementReportsNothing) {
  SimFixture f;
  const ReportedRun kRun = RunReported(
      "module t;\n"
      "  initial begin assert #0 (0) else ; $display(\"done\"); end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(kRun.out, "done\n");
  EXPECT_TRUE(kRun.reports.empty());
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DeferredAssertionReporting, AnOmittedActualOfTheActionTakesItsDefault) {
  SimFixture f;
  const ReportedRun kRun = RunReported(
      "module t;\n"
      "  function void note(int a = 5, int b = 6);\n"
      "    $display(\"%0d %0d\", a, b);\n"
      "  endfunction\n"
      "  initial assert #0 (0) else note(, 3);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(kRun.out, "5 3\n");
  EXPECT_TRUE(kRun.reports.empty());
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DeferredAssertionReporting, AReportFromADeclarationsInitializerMatures) {
  SimFixture f;
  const ReportedRun kRun = RunReported(
      "package p;\n"
      "  function int f(int a);\n"
      "    assert #0 (a > 5) else $error(\"low %0d\", a);\n"
      "    return a;\n"
      "  endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  int x = p::f(3);\n"
      "  initial #1 $display(\"%0d\", x);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(kRun.out, "3\n");
  EXPECT_EQ(SeverityMessages(kRun.reports), "ERROR: low 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
