#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/class_handle.h"
#include "simulator/lowerer.h"
#include "simulator/process.h"

using namespace delta;

namespace {

TEST(FineGrainProcessControlSimulation, SelfReturnsHandle) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial begin\n"
                      "    automatic process p = process::self();\n"
                      "    x = (p != null) ? 1 : 0;\n"
                      "  end\n"
                      "endmodule\n",
                      "x"),
            1u);
}

TEST(FineGrainProcessControlSimulation, StatusRunningForCurrentProcess) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial begin\n"
                      "    automatic process p = process::self();\n"
                      "    x = (p.status() == process::RUNNING) ? 1 : 0;\n"
                      "  end\n"
                      "endmodule\n",
                      "x"),
            1u);
}

TEST(FineGrainProcessControlSimulation, KillTerminatesChild) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [31:0] x;\n"
      "  initial begin\n"
      "    process p;\n"
      "    x = 0;\n"
      "    fork\n"
      "      begin\n"
      "        p = process::self();\n"
      "        #10 x = 99;\n"
      "      end\n"
      "    join_none\n"
      "    #1;\n"
      "    p.kill();\n"
      "    #20;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"x", 0u}});
}

TEST(FineGrainProcessControlSimulation, AwaitWaitsForTermination) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [31:0] a, b;\n"
      "  initial begin\n"
      "    process p;\n"
      "    fork\n"
      "      begin\n"
      "        p = process::self();\n"
      "        #5 a = 1;\n"
      "      end\n"
      "    join_none\n"
      "    #1;\n"
      "    p.await();\n"
      "    b = a;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 1u}, {"b", 1u}});
}

TEST(FineGrainProcessControlSimulation, SuspendAndResume) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [31:0] x;\n"
      "  initial begin\n"
      "    process p;\n"
      "    x = 0;\n"
      "    fork\n"
      "      begin\n"
      "        p = process::self();\n"
      "        #1 x = 1;\n"
      "        #1 x = 2;\n"
      "      end\n"
      "    join_none\n"
      "    #1;\n"
      "    p.suspend();\n"
      "    #10;\n"
      "    p.resume();\n"
      "    #5;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"x", 2u}});
}

TEST(FineGrainProcessControlSimulation, StatusFinishedAfterTermination) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial begin\n"
                      "    process p;\n"
                      "    fork\n"
                      "      begin\n"
                      "        p = process::self();\n"
                      "      end\n"
                      "    join_none\n"
                      "    #1;\n"
                      "    x = (p.status() == process::FINISHED) ? 1 : 0;\n"
                      "  end\n"
                      "endmodule\n",
                      "x"),
            1u);
}

TEST(FineGrainProcessControlSimulation, StatusKilledAfterKill) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial begin\n"
                      "    process p;\n"
                      "    fork\n"
                      "      begin\n"
                      "        p = process::self();\n"
                      "        #100;\n"
                      "      end\n"
                      "    join_none\n"
                      "    #1;\n"
                      "    p.kill();\n"
                      "    x = (p.status() == process::KILLED) ? 1 : 0;\n"
                      "  end\n"
                      "endmodule\n",
                      "x"),
            1u);
}

TEST(FineGrainProcessControlSimulation, KillTerminatesDescendants) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [31:0] x;\n"
      "  initial begin\n"
      "    process p;\n"
      "    x = 0;\n"
      "    fork\n"
      "      begin\n"
      "        p = process::self();\n"
      "        fork\n"
      "          #10 x = 99;\n"
      "        join_none\n"
      "        #100;\n"
      "      end\n"
      "    join_none\n"
      "    #1;\n"
      "    p.kill();\n"
      "    #20;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"x", 0u}});
}

TEST(FineGrainProcessControlSimulation, StatusWaitingForBlockedProcess) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [31:0] w;\n"
      "  logic [31:0] x;\n"
      "  initial begin\n"
      "    process p;\n"
      "    w = 0;\n"
      "    x = 0;\n"
      "    fork\n"
      "      begin\n"
      "        p = process::self();\n"
      "        #100 x = 1;\n"
      "      end\n"
      "    join_none\n"
      "    #1;\n"
      "    w = (p.status() == process::WAITING) ? 1 : 0;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"w", 1u}});
}

TEST(FineGrainProcessControlSimulation, KillOnFinishedProcessReapsDescendants) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [31:0] x;\n"
      "  initial begin\n"
      "    process child;\n"
      "    x = 0;\n"
      "    fork\n"
      "      begin\n"
      "        child = process::self();\n"
      "        fork\n"
      "          #100 x = 99;\n"
      "        join_none\n"
      "      end\n"
      "    join_none\n"
      "    #1;\n"
      "    child.kill();\n"
      "    #200;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"x", 0u}});
}

TEST(FineGrainProcessControlSimulation, ResumeNoEffectOnNonSuspended) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [31:0] x;\n"
      "  initial begin\n"
      "    process p;\n"
      "    fork\n"
      "      begin\n"
      "        p = process::self();\n"
      "        #5 x = 42;\n"
      "      end\n"
      "    join_none\n"
      "    #1;\n"
      "    p.resume();\n"
      "    #10;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"x", 42u}});
}

TEST(FineGrainProcessControlSimulation, SrandomMethodOnProcessHandle) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial begin\n"
      "    automatic process p = process::self();\n"
      "    p.srandom(99);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();

  auto* proc = f.ctx.FindProcessByHandle(kClassHandleMark | 1U);
  ASSERT_NE(proc, nullptr);
  EXPECT_EQ(proc->rng_seed, 99u);
}

TEST(FineGrainProcessControlSimulation, RandStateMethodsOnProcessHandle) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  string s;\n"
      "  int len_ok;\n"
      "  initial begin\n"
      "    automatic process p = process::self();\n"
      "    s = p.get_randstate();\n"
      "    p.set_randstate(s);\n"
      "    len_ok = (s.len() > 0) ? 1 : 0;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"len_ok", 1u}});

  auto* proc = f.ctx.FindProcessByHandle(kClassHandleMark | 1U);
  ASSERT_NE(proc, nullptr);
  EXPECT_TRUE(proc->rng_initialized);
}

TEST(FineGrainProcessControlSimulation, SuspendNoEffectOnFinished) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial begin\n"
                      "    process p;\n"
                      "    fork\n"
                      "      begin\n"
                      "        p = process::self();\n"
                      "      end\n"
                      "    join_none\n"
                      "    #1;\n"
                      "    p.suspend();\n"
                      "    x = (p.status() == process::FINISHED) ? 1 : 0;\n"
                      "  end\n"
                      "endmodule\n",
                      "x"),
            1u);
}

TEST(FineGrainProcessControlSimulation, AwaitOnCurrentProcessIsError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial begin\n"
      "    automatic process p = process::self();\n"
      "    p.await();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot await its own termination", 4, "9.7"));
}

TEST(FineGrainProcessControlSimulation, FunctionCannotSuspendItself) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  function void self_suspend();\n"
      "    automatic process p = process::self();\n"
      "    p.suspend();\n"
      "  endfunction\n"
      "  initial begin\n"
      "    self_suspend();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "function cannot suspend its own execution", 4,
                            "9.7"));
}

TEST(FineGrainProcessControlSimulation, TaskCanSuspendItself) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [31:0] x;\n"
      "  task self_suspend_task();\n"
      "    automatic process p = process::self();\n"
      "    p.suspend();\n"
      "  endtask\n"
      "  initial begin\n"
      "    x = 0;\n"
      "    fork\n"
      "      begin\n"
      "        self_suspend_task();\n"
      "      end\n"
      "    join_none\n"
      "    #5;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FineGrainProcessControlSimulation, SuspendDesensitizesWaitingProcess) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [31:0] x;\n"
      "  initial begin\n"
      "    process p;\n"
      "    x = 0;\n"
      "    fork\n"
      "      begin\n"
      "        p = process::self();\n"
      "        #10 x = 99;\n"
      "      end\n"
      "    join_none\n"
      "    #1;\n"
      "    p.suspend();\n"
      "    #20;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"x", 0u}});
}

TEST(FineGrainProcessControlSimulation, SuspendNoEffectOnAlreadySuspended) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial begin\n"
                      "    process p;\n"
                      "    fork\n"
                      "      begin\n"
                      "        p = process::self();\n"
                      "        #100;\n"
                      "      end\n"
                      "    join_none\n"
                      "    #1;\n"
                      "    p.suspend();\n"
                      "    p.suspend();\n"
                      "    x = (p.status() == process::SUSPENDED) ? 1 : 0;\n"
                      "  end\n"
                      "endmodule\n",
                      "x"),
            1u);
}

TEST(FineGrainProcessControlSimulation, SuspendNoEffectOnKilled) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [31:0] x;\n"
                      "  initial begin\n"
                      "    process p;\n"
                      "    fork\n"
                      "      begin\n"
                      "        p = process::self();\n"
                      "        #100;\n"
                      "      end\n"
                      "    join_none\n"
                      "    #1;\n"
                      "    p.kill();\n"
                      "    p.suspend();\n"
                      "    x = (p.status() == process::KILLED) ? 1 : 0;\n"
                      "  end\n"
                      "endmodule\n",
                      "x"),
            1u);
}

TEST(FineGrainProcessControlSimulation, KillOnFinalProcessIsError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  final begin\n"
      "    process p;\n"
      "    p = process::self();\n"
      "    p.kill();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  f.ctx.RunFinalBlocks();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "kill() acts only on a process", 5, "9.7"));
}

TEST(FineGrainProcessControlSimulation, SuspendOnFinalProcessIsError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  final begin\n"
      "    process p;\n"
      "    p = process::self();\n"
      "    p.suspend();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  f.ctx.RunFinalBlocks();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "suspend() acts only on a process", 5, "9.7"));
}

TEST(FineGrainProcessControlSimulation, ResumeOnFinalProcessIsError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  final begin\n"
      "    process p;\n"
      "    p = process::self();\n"
      "    p.resume();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  f.ctx.RunFinalBlocks();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "resume() acts only on a process", 5, "9.7"));
}

TEST(FineGrainProcessControlSimulation, AwaitOnFinalProcessIsError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  final begin\n"
      "    process p;\n"
      "    p = process::self();\n"
      "    p.await();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  f.ctx.RunFinalBlocks();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "await() acts only on a process", 5, "9.7"));
}

TEST(FineGrainProcessControlSimulation,
     KillOnAFinalProcessIsReportedAtTheCall) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial begin\n"
      "    process p;\n"
      "    p = process::self();\n"
      "    p.kill();\n"
      "  end\n"
      "  final begin\n"
      "    process q;\n"
      "    q = process::self();\n"
      "    q.kill();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  f.ctx.RunFinalBlocks();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "kill() acts only on a process", 10, "9.7"));
}

TEST(FineGrainProcessControlSimulation, KillOnFinalProcessNames9_7) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  final begin\n"
      "    process q;\n"
      "    q = process::self();\n"
      "    q.kill();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  f.ctx.RunFinalBlocks();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "kill() acts only on a process", 5, "9.7"));
}

TEST(FineGrainProcessControlSimulation, SuspendOnFinalProcessNames9_7) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  final begin\n"
      "    process q;\n"
      "    q = process::self();\n"
      "    q.suspend();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  f.ctx.RunFinalBlocks();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "suspend() acts only on a process", 5, "9.7"));
}

TEST(FineGrainProcessControlSimulation, ResumeOnFinalProcessNames9_7) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  final begin\n"
      "    process q;\n"
      "    q = process::self();\n"
      "    q.resume();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  f.ctx.RunFinalBlocks();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "resume() acts only on a process", 5, "9.7"));
}

TEST(FineGrainProcessControlSimulation, AwaitOnFinalProcessNames9_7) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  final begin\n"
      "    process q;\n"
      "    q = process::self();\n"
      "    q.await();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  f.ctx.RunFinalBlocks();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "await() acts only on a process", 5, "9.7"));
}

TEST(FineGrainProcessControlSimulation, AwaitOnSelfNames9_7) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial begin\n"
      "    automatic process me = process::self();\n"
      "    me.await();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot await its own termination", 4, "9.7"));
}

TEST(FineGrainProcessControlSimulation, FunctionSuspendingItselfNames9_7) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  function void stop_me();\n"
      "    automatic process me = process::self();\n"
      "    me.suspend();\n"
      "  endfunction\n"
      "  initial stop_me();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "function cannot suspend its own", 4, "9.7"));
}

}  // namespace
