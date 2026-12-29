#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_severity_reports.h"
#include "simulator/cover_results.h"
#include "simulator/sim_context.h"

using namespace delta;

namespace {

const char kSay[] =
    "  function void say(input string s); $display(\"%0t %s\", $time, s); "
    "endfunction\n";

std::string Module(const std::string& items, const std::string& outside = "") {
  return outside +
         "module t;\n"
         "  logic a = 0, en = 1, q, clk = 0, started = 0;\n"
         "  event never;\n" +
         kSay + items + "endmodule\n";
}

std::string Captured(const std::string& src) {
  SimFixture f;
  std::string out = RunCapture(src, f);
  EXPECT_FALSE(f.diag.HasErrors());
  return out;
}

std::string HeldProcedure(const std::string& assertion,
                          const std::string& name = "p") {
  return "  initial begin : " + name + "\n    " + assertion +
         ";\n    @(never);\n  end\n";
}

TEST(DisableOutermostScopeLive, AnotherProcessFlushesAssumeAndCoverReports) {
  for (const char* assertion :
       {"assume #0 (0) else say(\"p\")", "c: cover #0 (1) say(\"p\")"}) {
    SimFixture f;
    EXPECT_EQ(
        RunCapture(
            Module(HeldProcedure(assertion) + "  initial #0 disable p;\n"), f),
        "")
        << assertion;
    for (const auto& r : f.ctx.ImmediateCovers().Results()) {
      EXPECT_EQ(r.succeeded, 0u) << r.scope;
    }
  }
}

TEST(DisableOutermostScopeLive, AnotherProcessFlushesEveryProcedureKind) {
  for (const char* items : {"  always_comb begin : p\n"
                            "    q = a;\n"
                            "    assert #0 (a) else say(\"p\");\n"
                            "  end\n"
                            "  initial #0 disable p;\n",
                            "  always_latch begin : p\n"
                            "    if (en) q = a;\n"
                            "    assert #0 (a) else say(\"p\");\n"
                            "  end\n"
                            "  initial #0 disable p;\n",
                            "  always_ff @(posedge clk) begin : p\n"
                            "    assert #0 (0) else say(\"p\");\n"
                            "  end\n"
                            "  initial begin #1 clk = 1; #0 disable p; end\n",
                            "  initial fork : p\n"
                            "    begin assert #0 (0) else say(\"p\"); end\n"
                            "    @(never);\n"
                            "  join\n"
                            "  initial #0 disable p;\n"}) {
    EXPECT_EQ(Captured(Module(items)), "") << items;
  }
}

TEST(DisableOutermostScopeLive, AnotherProcessFlushesAnInstancesProcedure) {
  EXPECT_EQ(Captured(Module(
                "  ifc i();\n  initial #0 disable i.pi;\n",
                std::string("interface ifc;\n  event never;\n") + kSay +
                    HeldProcedure("assert #0 (0) else say(\"pi\")", "pi") +
                    "endinterface\n")),
            "");
  EXPECT_EQ(Captured(Module(
                "  sub s();\n  initial #0 disable s.ps;\n",
                std::string("module sub;\n  event never;\n") + kSay +
                    HeldProcedure("assert #0 (0) else say(\"ps\")", "ps") +
                    "endmodule\n")),
            "");
}

TEST(DisableOutermostScopeLive, AnotherProgramProcessFlushesAProgramProcedure) {
  EXPECT_EQ(Captured(std::string("program pg;\n  logic started = 0;\n"
                                 "  event never;\n") +
                     kSay +
                     "  initial begin : pp\n"
                     "    assert #0 (0) else say(\"pp\");\n"
                     "    started = 1;\n"
                     "    @(never);\n"
                     "  end\n"
                     "  initial begin wait (started); disable pp; end\n"
                     "endprogram\n"
                     "module tb; pg u(); endmodule\n"),
            "");
}

TEST(DisableOutermostScopeLive, DISABLED_ASelfDisableFlushesEveryReportKind) {
  for (const char* assertion :
       {"assert #0 (0) else say(\"p\");", "assert final (0) else say(\"p\");",
        "assume #0 (0) else say(\"p\");", "assert #0 (0);",
        "c: cover #0 (1) say(\"p\");",
        "assert #0 (0) else say(\"p1\"); assert #0 (0) else say(\"p2\");"}) {
    SimFixture f;
    ReportedRun run =
        RunReported(Module(std::string("  initial begin : p\n    ") +
                           assertion + "\n    disable p;\n  end\n"),
                    f);
    EXPECT_EQ(run.out, "") << assertion;
    EXPECT_EQ(SeverityMessages(run.reports), "") << assertion;
    for (const auto& r : f.ctx.ImmediateCovers().Results()) {
      EXPECT_EQ(r.succeeded, 0u) << r.scope;
    }
  }
}

TEST(DisableOutermostScopeLive, DISABLED_AnAlwaysSelfDisableFlushesAndRearms) {
  EXPECT_EQ(Captured(Module("  always @(a) begin : p\n"
                            "    say(\"p ran\");\n"
                            "    assert #0 (0) else say(\"p reported\");\n"
                            "    disable p;\n"
                            "  end\n"
                            "  initial begin #1 a = 1; #1 a = 0; end\n")),
            "1 p ran\n2 p ran\n");
}

TEST(DisableOutermostScopeLive,
     DISABLED_ASelfDisableFromANestedBlockOrACalledTaskFlushes) {
  for (const char* items : {"  initial begin : p\n"
                            "    begin : inner\n"
                            "      assert #0 (0) else say(\"p\");\n"
                            "      disable p;\n"
                            "    end\n"
                            "  end\n",
                            "  task kill; disable p; endtask\n"
                            "  initial begin : p\n"
                            "    assert #0 (0) else say(\"p\");\n"
                            "    kill();\n"
                            "  end\n"}) {
    EXPECT_EQ(Captured(Module(items)), "") << items;
  }
}

TEST(DisableOutermostScopeLive, ABranchDisablingItsForkJoinFlushes) {
  EXPECT_EQ(Captured(Module("  initial fork : p\n"
                            "    begin assert #0 (0) else say(\"p\"); "
                            "@(never); end\n"
                            "    disable p;\n"
                            "  join\n")),
            "");
}

TEST(DisableOutermostScopeLive, DISABLED_AProgramProcedureSelfDisableFlushes) {
  EXPECT_EQ(Captured(std::string("program pg;\n") + kSay +
                     "  initial begin : pp\n"
                     "    assert #0 (0) else say(\"pp\");\n"
                     "    disable pp;\n"
                     "  end\n"
                     "endprogram\n"
                     "module tb; pg u(); endmodule\n"),
            "");
}

TEST(DisableNonOutermostScopeLive, TaskDisableDoesNotFlushAFinalReport) {
  EXPECT_EQ(Captured(Module("  task tk;\n"
                            "    disable tk;\n"
                            "  endtask\n"
                            "  initial begin : p\n"
                            "    assert final (0) else say(\"p\");\n"
                            "    tk();\n"
                            "  end\n")),
            "0 p\n");
}

TEST(DisableNonOutermostScopeLive,
     AnInnerBlockDisabledFromOutsideKeepsReports) {
  EXPECT_EQ(Captured(Module("  initial begin : p\n"
                            "    begin : inner\n"
                            "      assert #0 (0) else say(\"p\");\n"
                            "      @(never);\n"
                            "    end\n"
                            "  end\n"
                            "  initial #0 disable p.inner;\n")),
            "0 p\n");
}

TEST(DisableOutermostScopeLive, AFunctionFlushesTheProcedureItDisables) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  function void stop(); disable p; endfunction\n"
                       "  initial begin : p\n"
                       "    assert #0 (0) else $display(\"p reported\");\n"
                       "    #5 $display(\"p ran on\");\n"
                       "  end\n"
                       "  initial #0 stop();\n"
                       "  initial #9 $display(\"end\");\n"
                       "endmodule\n",
                       f),
            "end\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableOutermostScopeLive, AnotherInstancesReportStays) {
  {
    SimFixture f;
    EXPECT_EQ(
        RunCapture("module child #(parameter int ID = 0);\n"
                   "  initial begin : p\n"
                   "    assert #0 (0) else $display(\"%0d reported\", ID);\n"
                   "    #(ID) $display(\"%0d ran on\", ID);\n"
                   "  end\n"
                   "endmodule\n"
                   "module top;\n"
                   "  child #(5) u();\n"
                   "  child #(6) v();\n"
                   "  function void stop(); disable v.p; endfunction\n"
                   "  initial #0 stop();\n"
                   "endmodule\n",
                   f),
        "5 reported\n"
        "5 ran on\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
  {
    SimFixture f;
    EXPECT_EQ(
        RunCapture("module child #(parameter int ID = 0);\n"
                   "  initial begin : p\n"
                   "    assert #0 (0) else $display(\"%0d reported\", ID);\n"
                   "    #(ID) $display(\"%0d ran on\", ID);\n"
                   "  end\n"
                   "endmodule\n"
                   "module top;\n"
                   "  child #(5) u();\n"
                   "  child #(6) v();\n"
                   "  initial #0 disable v.p;\n"
                   "endmodule\n",
                   f),
        "5 reported\n"
        "5 ran on\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(DisableOutermostScopeLive, AnotherGenerateBlocksReportStays) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  for (genvar i = 0; i < 2; i++) begin : g\n"
                 "    initial begin : p\n"
                 "      assert #0 (0) else $display(\"%0d reported\", i);\n"
                 "      #5 $display(\"%0d ran on\", i);\n"
                 "    end\n"
                 "    if (i == 1) initial #0 disable p;\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 reported\n"
      "0 ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableOutermostScopeLive,
     DisablingATaskLeavesALikeNamedProceduresReport) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module child;\n"
                 "  initial begin : p\n"
                 "    assert #0 (0) else $display(\"child reported\");\n"
                 "    #5 $display(\"child ran on\");\n"
                 "  end\n"
                 "endmodule\n"
                 "module top;\n"
                 "  child u();\n"
                 "  task p(); #7 $display(\"task ran on\"); endtask\n"
                 "  initial begin p(); $display(\"back at %0d\", $time); end\n"
                 "  initial #0 disable p;\n"
                 "endmodule\n",
                 f),
      "back at 0\n"
      "child reported\n"
      "child ran on\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DisableOutermostScopeLive, AProcedureInATaskOfAnotherInstanceIsFlushed) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  task wait5(); #5; endtask\n"
                       "endmodule\n"
                       "module top;\n"
                       "  child u();\n"
                       "  initial begin : p\n"
                       "    assert #0 (0) else $display(\"p reported\");\n"
                       "    u.wait5();\n"
                       "  end\n"
                       "  initial #0 disable p;\n"
                       "  initial #9 $display(\"end\");\n"
                       "endmodule\n",
                       f),
            "end\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
