#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(FineGrainProcessControlHandles,
     SelfGivesOneHandlePerProcessAndDistinctOnesAcross) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process a, b, c;\n"
                       "  initial begin\n"
                       "    a = process::self(); b = process::self();\n"
                       "    fork c = process::self(); join\n"
                       "    $display(\"%0d %0d\", a == b, a == c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlHandles,
     DISABLED_AHandleHeldInAPackageControlsItsProcess) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk; process gp; endpackage\n"
                       "module t; int x;\n"
                       "  initial begin\n"
                       "    fork begin pk::gp = process::self(); #5 x = 1; end "
                       "join_none\n"
                       "    #1 pk::gp.kill();\n"
                       "    #9 $display(\"x=%0d %s\", x, "
                       "pk::gp.status().name());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "x=0 KILLED\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlHandles,
     DISABLED_AHandleHeldInAnInterfaceControlsItsProcess) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc; process ip; endinterface\n"
                       "module t; ifc i(); int x;\n"
                       "  initial begin\n"
                       "    fork begin i.ip = process::self(); #5 x = 1; end "
                       "join_none\n"
                       "    #1 i.ip.await();\n"
                       "    $display(\"%0t x=%0d %s\", $time, x, "
                       "i.ip.status().name());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 x=1 FINISHED\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlStatus, StatusIsWaitingInEveryBlockingStatement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t; process pe, pw, pj, pa; event e; bit go;\n"
                 "  initial begin\n"
                 "    fork begin pe = process::self(); @e; end join_none\n"
                 "    fork begin pw = process::self(); wait (go); end "
                 "join_none\n"
                 "    fork begin pj = process::self(); fork #9; join end "
                 "join_none\n"
                 "    fork begin pa = process::self(); #1 pj.await(); end "
                 "join_none\n"
                 "    #2 $display(\"%s %s %s %s\", pe.status().name(),\n"
                 "                pw.status().name(), pj.status().name(),\n"
                 "                pa.status().name());\n"
                 "    -> e; go = 1;\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "WAITING WAITING WAITING WAITING\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlStatus, DisablingANamedForkLeavesItsProcessKilled) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process p; int x;\n"
                       "  initial begin\n"
                       "    fork : f\n"
                       "      begin p = process::self(); #5 x = 1; end\n"
                       "    join_none\n"
                       "    #1 disable f;\n"
                       "    #10 $display(\"%s x=%0d\", p.status().name(), x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "KILLED x=0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlKill, AProcessKillingItselfStopsAtTheCall) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process p; int x;\n"
                       "  initial begin\n"
                       "    fork begin p = process::self(); x = 1; p.kill(); "
                       "x = 2; end join_none\n"
                       "    #1 $display(\"x=%0d %s\", x, p.status().name());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "x=1 KILLED\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlKill, KillingASuspendedProcessLeavesItKilled) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process p; int x;\n"
                       "  initial begin\n"
                       "    fork begin p = process::self(); #5 x = 1; end "
                       "join_none\n"
                       "    #1 p.suspend(); p.kill(); p.resume();\n"
                       "    #10 $display(\"x=%0d %s\", x, p.status().name());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "x=0 KILLED\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlAwait, AwaitOnAnEndedProcessReturnsAtOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process p, q;\n"
                       "  initial begin\n"
                       "    fork begin p = process::self(); #1; end join_none\n"
                       "    fork begin q = process::self(); #9; end join_none\n"
                       "    #2 q.kill();\n"
                       "    #1 p.await(); q.await();\n"
                       "    $display(\"%0t\", $time);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlSuspend, AFunctionMaySuspendAnotherProcess) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process p; int x;\n"
                       "  function void stop(process h); h.suspend(); "
                       "endfunction\n"
                       "  initial begin\n"
                       "    fork begin p = process::self(); #5 x = 1; end "
                       "join_none\n"
                       "    #1 stop(p);\n"
                       "    #10 $display(\"x=%0d %s\", x, p.status().name());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "x=0 SUSPENDED\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlSuspend,
     APackageFunctionSuspendingItsOwnProcessIsAnError) {
  SimFixture f;
  RunCapture(
      "package pk;\n"
      "  function void halt(); process::self().suspend(); endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  initial pk::halt();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "function cannot suspend its own execution", 2,
                            "9.7"));
}

TEST(FineGrainProcessControlSuspend,
     DISABLED_AClassFunctionSuspendingItsOwnProcessIsAnError) {
  SimFixture f;
  RunCapture(
      "class C;\n"
      "  function void halt();\n"
      "    process::self().suspend();\n"
      "  endfunction\n"
      "endclass\n"
      "module t; C c = new;\n"
      "  initial c.halt();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "function cannot suspend its own execution", 3,
                            "9.7"));
}

TEST(FineGrainProcessControlResume, ResumeOnAnEndedProcessHasNoEffect) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process p, q;\n"
                       "  initial begin\n"
                       "    fork begin p = process::self(); end join_none\n"
                       "    fork begin q = process::self(); #9; end join_none\n"
                       "    #1 q.kill(); p.resume(); q.resume();\n"
                       "    $display(\"%s %s\", p.status().name(), "
                       "q.status().name());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "FINISHED KILLED\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlResume,
     AResumedModuleProcessRunsInTheActiveRegion) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process h; int r;\n"
                       "  initial begin\n"
                       "    h = process::self(); h.suspend();\n"
                       "    $display(\"r=%0d @%0t\", r, $time);\n"
                       "  end\n"
                       "  initial begin #1 h.resume(); r <= 1; end\n"
                       "endmodule\n",
                       f),
            "r=0 @1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlRestriction,
     AnAlwaysProcessAndItsForkAreSuspendedResumedAndKilled) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process a, k; int n, m; bit clk;\n"
                       "  always begin a = process::self(); #2 n++; end\n"
                       "  always @(posedge clk) fork begin k = "
                       "process::self(); #3 m++; end join_none\n"
                       "  initial begin\n"
                       "    #0 clk = 1;\n"
                       "    #3 a.suspend();\n"
                       "    #5 a.resume(); k.await();\n"
                       "    #1 a.kill();\n"
                       "    #5 $display(\"n=%0d m=%0d %s\", n, m, "
                       "a.status().name());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=2 m=1 KILLED\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlRestriction,
     KillOnAContinuousAssignmentProcessIsAnError) {
  SimFixture f;
  RunCapture(
      "module t; logic a, y;\n"
      "  function automatic logic f(logic v);\n"
      "    process::self().kill();\n"
      "    return v;\n"
      "  endfunction\n"
      "  assign y = f(a);\n"
      "  initial #1 a = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "kill() acts only on a process", 3, "9.7"));
}

TEST(FineGrainProcessControlStatus,
     AKilledProcessStaysKilledWhenItsWaitComesTrue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t; process p; bit go; int x;\n"
                       "  initial begin\n"
                       "    fork begin p = process::self(); wait (go); x = 1; "
                       "end join_none\n"
                       "    #1 p.kill();\n"
                       "    #1 go = 1;\n"
                       "    #1 $display(\"%s x=%0d\", p.status().name(), x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "KILLED x=0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlKill,
     AKilledAlwaysStaysKilledWhenAStaticElementItReadsChanges) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; static int a[2]; endclass\n"
                       "  process p;\n"
                       "  int v, x;\n"
                       "  always @* begin\n"
                       "    p = process::self();\n"
                       "    x = C::a[1] + v;\n"
                       "    $display(\"x %0d at %0t\", x, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 v = 1;\n"
                       "    #1 p.kill();\n"
                       "    #1 C::a[1] = 4;\n"
                       "    #1 $display(\"%s x=%0d\", p.status().name(), x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "x 1 at 1\nKILLED x=1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlSuspend,
     ASuspendedAlwaysMissesAStaticElementChangeUntilResumed) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; static int a[2]; endclass\n"
                       "  process p;\n"
                       "  int v, x;\n"
                       "  always @* begin\n"
                       "    p = process::self();\n"
                       "    x = C::a[1] + v;\n"
                       "    $display(\"x %0d at %0t\", x, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 v = 1;\n"
                       "    #1 p.suspend();\n"
                       "    #1 C::a[1] = 4;\n"
                       "    #1 p.resume();\n"
                       "    #1 C::a[1] = 6;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "x 1 at 1\nx 7 at 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlHandles,
     SelfInAStrobeAndAForceIsTheProcessOfTheStatement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  process p, kept;\n"
                       "  int k, w;\n"
                       "  function automatic int keep();\n"
                       "    kept = process::self();\n"
                       "    $strobe(\"%0d\", p == process::self());\n"
                       "    return 1;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    p = process::self();\n"
                       "    force w = k + keep();\n"
                       "    #2 $display(\"%0d\", w);\n"
                       "    release w;\n"
                       "    #1 $display(\"%0d %0d\", kept == p,\n"
                       "                kept.status() == process::RUNNING);\n"
                       "  end\n"
                       "  initial #1 k = 4;\n"
                       "endmodule\n",
                       f),
            "1\n1\n5\n1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlSuspend,
     AFunctionAForceCallsAgainCannotSuspendTheProcessOfTheStatement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int k, w;\n"
                       "  function automatic int halt();\n"
                       "    if (k > 0) process::self().suspend();\n"
                       "    return 1;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    force w = k + halt();\n"
                       "    #2 $display(\"%0d\", w);\n"
                       "  end\n"
                       "  initial #1 k = 4;\n"
                       "endmodule\n",
                       f),
            "5\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "function cannot suspend its own execution", 4,
                            "9.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(FineGrainProcessControlHandles, AMethodThroughANullHandleStopsNoProcess) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  process p;\n"
                       "  int n;\n"
                       "  initial begin #1 n = 1; #2 n = 2; end\n"
                       "  initial begin\n"
                       "    p.suspend();\n"
                       "    p.kill();\n"
                       "    p.resume();\n"
                       "    #2 $display(\"%b %0d\", p == null, n);\n"
                       "    #2 $display(\"%0d\", n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1\n2\n");
}

}  // namespace
