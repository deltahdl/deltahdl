#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(TaskAndFunctionNameResolutionSimulation,
     CuScopeFunctionReturnsValueWhenCalledFromModule) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "function int cu_add(int a, int b);\n"
      "  return a + b;\n"
      "endfunction\n"
      "module m;\n"
      "  integer x;\n"
      "  initial x = cu_add(4, 5);\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 9u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     CuScopeTaskExecutesWhenCalledFromModule) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "task cu_set(output int v);\n"
      "  v = 1;\n"
      "endtask\n"
      "module m;\n"
      "  int x;\n"
      "  initial cu_set(x);\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 1u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     TaskBodyResolvesBareCallToCompilationUnitFunction) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "function int f(int y);\n"
      "  return y + 1;\n"
      "endfunction\n"
      "module m;\n"
      "  integer r;\n"
      "  task t;\n"
      "    r = f(1);\n"
      "  endtask\n"
      "  initial t();\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 2u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     ModuleLocalFunctionTakesPrecedenceOverCompilationUnit) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "function int f(int a);\n"
      "  return a + 100;\n"
      "endfunction\n"
      "module m;\n"
      "  function int f(int a);\n"
      "    return a;\n"
      "  endfunction\n"
      "  integer x;\n"
      "  initial x = f(7);\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 7u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     CuScopeFunctionResolvesAcrossMultipleHierarchyLevels) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "function int cu_id(int a);\n"
      "  return a;\n"
      "endfunction\n"
      "module leaf;\n"
      "  integer x;\n"
      "  initial x = cu_id(42);\n"
      "endmodule\n"
      "module mid;\n"
      "  leaf l1();\n"
      "endmodule\n"
      "module top;\n"
      "  mid m1();\n"
      "endmodule\n",
      f, "m1.l1.x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 42u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     CuScopeFunctionResolvesFromSiblingModuleInstances) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "function int cu_double(int a);\n"
      "  return a * 2;\n"
      "endfunction\n"
      "module child;\n"
      "  integer x;\n"
      "  initial x = cu_double(3);\n"
      "endmodule\n"
      "module top;\n"
      "  child c1();\n"
      "  child c2();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* v1 = f.ctx.FindVariable("c1.x");
  auto* v2 = f.ctx.FindVariable("c2.x");
  ASSERT_NE(v1, nullptr);
  ASSERT_NE(v2, nullptr);
  EXPECT_EQ(v1->value.ToUint64(), 6u);
  EXPECT_EQ(v2->value.ToUint64(), 6u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     CuScopeFunctionResolvesBareCallInsideAnotherCuFunction) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "function int cu_inner(int a);\n"
      "  return a + 1;\n"
      "endfunction\n"
      "function int cu_outer(int a);\n"
      "  return cu_inner(a) + 10;\n"
      "endfunction\n"
      "module m;\n"
      "  integer x;\n"
      "  initial x = cu_outer(5);\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 16u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     ForwardDefinedCompilationUnitFunctionResolvesAndExecutes) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module m;\n"
      "  integer x;\n"
      "  initial x = later_add(4, 5);\n"
      "endmodule\n"
      "function int later_add(int a, int b);\n"
      "  return a + b;\n"
      "endfunction\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 9u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     ForwardDefinedCompilationUnitTaskResolvesAndExecutes) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module m;\n"
      "  int x;\n"
      "  initial later_set(x);\n"
      "endmodule\n"
      "task later_set(output int v);\n"
      "  v = 42;\n"
      "endtask\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 42u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     CompilationUnitFunctionBodyCallsForwardDefinedCompilationUnitFunction) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "function int caller(int a);\n"
      "  return f(a) + 100;\n"
      "endfunction\n"
      "module m;\n"
      "  integer x;\n"
      "  initial x = caller(10);\n"
      "endmodule\n"
      "function int f(int y);\n"
      "  return y + 1;\n"
      "endfunction\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 111u);
}

TEST(TaskAndFunctionNameResolutionSimulation,
     UnitTaskCallFromGenerateBlockReachesTheUnitFunction) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  function void f();\n"
                       "    $display(\"p::f\");\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "task t;\n"
                       "  int x;\n"
                       "  x = f(1);\n"
                       "  $display(\"%0d\", x);\n"
                       "endtask\n"
                       "function int f(int y);\n"
                       "  return y + 1;\n"
                       "endfunction\n"
                       "module top;\n"
                       "  import p::*;\n"
                       "  if (1) begin : b\n"
                       "    initial begin f(); #1 t(); end\n"
                       "    function void f();\n"
                       "      $display(\"top.b.f\");\n"
                       "    endfunction\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "top.b.f\n2\n");
}

TEST(TaskAndFunctionNameResolutionSimulation,
     UnitTaskCallReachesTheUnitFunctionAheadOfTheCallersOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("task t;\n"
                       "  $display(\"%0d\", f(1));\n"
                       "endtask\n"
                       "function int f(int y);\n"
                       "  return y + 1;\n"
                       "endfunction\n"
                       "module top;\n"
                       "  function int f(int y);\n"
                       "    return y + 100;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    $display(\"%0d\", f(1));\n"
                       "    t();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "101\n2\n");
}

TEST(TaskAndFunctionNameResolutionSimulation,
     TopsBareCallRunsItsOwnTaskAheadOfAnInstancesOfTheSameName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  task t; $display(\"child.t\"); endtask\n"
                       "endmodule\n"
                       "module top;\n"
                       "  child c();\n"
                       "  task t; $display(\"top.t\"); endtask\n"
                       "  initial t();\n"
                       "endmodule\n",
                       f),
            "top.t\n");
}

TEST(TaskAndFunctionNameResolutionSimulation,
     TopsBareCallRunsTheUnitsFunctionAheadOfAnInstancesOfTheSameName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("function void f; $display(\"unit.f\"); endfunction\n"
                       "module child;\n"
                       "  function void f; $display(\"child.f\"); endfunction\n"
                       "endmodule\n"
                       "module top;\n"
                       "  child c();\n"
                       "  initial f();\n"
                       "endmodule\n",
                       f),
            "unit.f\n");
}

TEST(TaskAndFunctionNameResolutionSimulation,
     ABareCallFindsTheModulesSubroutineAheadOfAGenerateBlocks) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  function int g(int a); return a * 2; endfunction\n"
                 "  task t(output int y); y = 1; endtask\n"
                 "  int r1, r2, r3, r4;\n"
                 "  if (1) begin : gb\n"
                 "    function int g(int a); return a + 100; "
                 "endfunction\n"
                 "    task t(output int y); y = 2; endtask\n"
                 "    int q1, q2;\n"
                 "    initial begin q1 = g(1); t(q2); end\n"
                 "  end\n"
                 "  initial begin\n"
                 "    r1 = g(21);\n"
                 "    t(r2);\n"
                 "    r3 = gb.g(1);\n"
                 "    gb.t(r4);\n"
                 "    #1 $display(\"%0d %0d %0d %0d %0d %0d\", r1, r2, r3, "
                 "r4, gb.q1, gb.q2);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "42 1 101 2 101 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SubroutineNameSearchRun, TheUnitsFunctionBeatsAParentInstances) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "function int f();\n  return 2;\nendfunction\n"
                "module child;\n  initial $display(\"%0d\", f());\nendmodule\n"
                "module t;\n  function int f();\n    return 7;\n"
                "  endfunction\n  child c();\nendmodule\n",
                f),
            "2\n");
}

TEST(SubroutineNameSearchRun, AClassMethodReachesTheUnitsFunction) {
  SimFixture f;
  EXPECT_EQ(
      RunCaptureAllTops("function int f();\n  return 2;\nendfunction\n"
                        "module t;\n  class C;\n"
                        "    function int m();\n      return f();\n"
                        "    endfunction\n  endclass\n  C c;\n"
                        "  initial begin\n    c = new;\n"
                        "    $display(\"%0d\", c.m());\n  end\nendmodule\n",
                        f),
      "2\n");
}

TEST(SubroutineNameSearchRun, ABareEnableRunsAnEnclosingModulesTask) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "module child;\n  initial t;\nendmodule\n"
                "module top;\n  int x;\n  task t;\n    x = 3;\n  endtask\n"
                "  child c();\n  initial #1 $display(\"%0d\", x);\n"
                "endmodule\n",
                f),
            "3\n");
}

TEST(SubroutineNameSearchRun, ABareCallReachesAFunctionTwoLevelsUp) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "module leaf;\n  initial $display(\"%0d\", sq(3));\nendmodule\n"
                "module mid;\n  leaf l();\nendmodule\n"
                "module top;\n"
                "  function int sq(int a);\n    return a * 4;\n"
                "  endfunction\n  mid m();\nendmodule\n",
                f),
            "12\n");
}

TEST(SubroutineNameSearchRun, AnEnclosingFunctionReadsItsOwnInstance) {
  SimFixture f;
  EXPECT_EQ(
      RunCaptureAllTops("module child;\n  initial #1 $display(\"%0d\", rd());\n"
                        "endmodule\n"
                        "module top;\n  int g = 7;\n"
                        "  function int rd();\n    return g;\n  endfunction\n"
                        "  child c();\nendmodule\n",
                        f),
      "7\n");
}

TEST(SubroutineNameSearchRun, EachChildCallsItsOwnEnclosingFunction) {
  SimFixture f;
  std::string out = RunCaptureAllTops(
      "module child;\n  initial #1 $display(\"%0d\", rd());\nendmodule\n"
      "module p1;\n  int g = 7;\n"
      "  function int rd();\n    return g;\n  endfunction\n"
      "  child c();\nendmodule\n"
      "module p2;\n  int g = 12;\n"
      "  function int rd();\n    return g;\n  endfunction\n"
      "  child c();\nendmodule\n"
      "module top;\n  p1 a();\n  p2 b();\nendmodule\n",
      f);
  EXPECT_NE(out.find("7\n"), std::string::npos);
  EXPECT_NE(out.find("12\n"), std::string::npos);
}

TEST(SubroutineNameSearchRun, EachChildEnablesItsOwnEnclosingTask) {
  SimFixture f;
  std::string out = RunCaptureAllTops(
      "module child;\n  initial #1 t;\nendmodule\n"
      "module p1 #(int K = 0);\n  int n;\n"
      "  task t;\n    #1 n = K + 1;\n    $display(\"p1 %0d\", n);\n"
      "  endtask\n"
      "  child c();\nendmodule\n"
      "module p2;\n  int n = 12;\n"
      "  task t;\n    $display(\"p2 %0d\", n);\n  endtask\n"
      "  child c();\nendmodule\n"
      "module top;\n  p1 #(5) a();\n  p1 #(10) b();\n  p2 d();\nendmodule\n",
      f);
  EXPECT_EQ(out, "p2 12\np1 6\np1 11\n");
}

TEST(SubroutineNameSearchRun, AnInterfaceReachesItsModulesTask) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "interface ifc;\n  initial t;\nendinterface\n"
                "module top;\n  int x;\n  task t;\n    x = 3;\n  endtask\n"
                "  ifc i();\n  initial #1 $display(\"%0d\", x);\nendmodule\n",
                f),
            "3\n");
}

TEST(SubroutineNameSearchRun, AProgramReachesItsModulesTask) {
  SimFixture f;
  EXPECT_EQ(RunCaptureThroughFinals(
                ElaborateSrc,
                "program prg;\n  initial t;\nendprogram\n"
                "module top;\n  int x;\n  task t;\n    x = 3;\n  endtask\n"
                "  prg p();\n  final $display(\"%0d\", x);\nendmodule\n",
                f),
            "3\n");
}

TEST(SubroutineNameSearchRun, ABareDisableEndsAnEnclosingModulesBlock) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "module child;\n  initial #1 disable blk;\nendmodule\n"
                "module top;\n  child c();\n"
                "  initial begin : blk\n    #5 $display(\"not ended\");\n"
                "  end\n  initial #10 $display(\"done\");\nendmodule\n",
                f),
            "done\n");
}

TEST(SubroutineNameSearchRun, ABareGenerateBlockNameReachesTheEnclosingOne) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "module child;\n  initial #1 $display(\"%0d\", g.v);\n"
                "endmodule\n"
                "module top;\n  if (1) begin : g\n    int v = 4;\n  end\n"
                "  child c();\nendmodule\n",
                f),
            "4\n");
}

TEST(SubroutineNameSearchRun, ASiblingInstancesTaskIsNotFound) {
  SimFixture f;
  RunCaptureAllTops(
      "module sib;\n  task t;\n  endtask\nendmodule\n"
      "module top;\n  sib s();\n  initial t;\nendmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undeclared identifier 't'",
                            7, "23.9"));
}

TEST(SubroutineOfAGenerateBlock, EachBlocksCallReachesItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  function int f(); return 9; endfunction\n"
                       "  if (1) begin : g1\n"
                       "    function int f(); return 1; endfunction\n"
                       "    initial $display(\"%0d\", f());\n"
                       "  end\n"
                       "  if (1) begin : g2\n"
                       "    function int f(); return 2; endfunction\n"
                       "    initial #1 $display(\"%0d\", f());\n"
                       "    if (1) begin : h\n"
                       "      initial #2 $display(\"%0d\", f());\n"
                       "    end\n"
                       "  end\n"
                       "  initial #3 $display(\"%0d %0d\", f(), g1.f());\n"
                       "endmodule\n",
                       f),
            "1\n2\n2\n9 1\n");
}

TEST(SubroutineOfAGenerateBlock, AnUnnamedBlocksCallReachesItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  if (1) begin\n"
                       "    function int f(); return 1; endfunction\n"
                       "    initial $display(\"%0d\", f());\n"
                       "  end\n"
                       "  if (1) begin\n"
                       "    function int f(); return 2; endfunction\n"
                       "    initial #1 $display(\"%0d\", f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n2\n");
}

TEST(SubroutineOfAGenerateBlock, EachLoopInstancesCallReadsItsOwnGenvar) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  for (genvar i = 0; i < 3; i++) begin : l\n"
                       "    int kept;\n"
                       "    function int f(); return 10 + i; endfunction\n"
                       "    task keep(); kept = 20 + i; endtask\n"
                       "    initial #(i) begin\n"
                       "      keep();\n"
                       "      $display(\"%0d %0d\", f(), kept);\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "10 20\n11 21\n12 22\n");
}

TEST(SubroutineOfAGenerateBlock, AModulesFunctionCallsTheModulesOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  int x = 5;\n"
                       "  function int f(); return 9; endfunction\n"
                       "  function int through(); return f() + x; endfunction\n"
                       "  if (1) begin : g\n"
                       "    int x = 100;\n"
                       "    function int f(); return 1; endfunction\n"
                       "    initial $display(\"%0d\", through());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "14\n");
}

TEST(SubroutineOfAGenerateBlock, AClassOfTheModuleCallsTheModulesOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  function int f(); return 9; endfunction\n"
                       "  class c;\n"
                       "    function int m(); return f(); endfunction\n"
                       "  endclass\n"
                       "  if (1) begin : g\n"
                       "    function int f(); return 1; endfunction\n"
                       "    c h;\n"
                       "    initial begin h = new; $display(\"%0d\", h.m()); "
                       "end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "9\n");
}

TEST(SubroutineOfAGenerateBlock, AnInstanceInTheBlockReachesTheBlocks) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  initial #1 $display(\"%0d\", f());\n"
                       "endmodule\n"
                       "module top;\n"
                       "  function int f(); return 9; endfunction\n"
                       "  if (1) begin : g1\n"
                       "    int v = 1;\n"
                       "    function int f(); return v; endfunction\n"
                       "    child c();\n"
                       "  end\n"
                       "  if (1) begin : g2\n"
                       "    function int f(); return 2; endfunction\n"
                       "    if (1) begin : h\n"
                       "      initial #2 $display(\"%0d\", f());\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n2\n");
}

TEST(SubroutineOfAGenerateBlock, APathReadsTheModulesOwnStaticLocal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  function int g(int a);\n"
                 "    static int x = 3;\n"
                 "    return a + x;\n"
                 "  endfunction\n"
                 "  if (1) begin : gb\n"
                 "    function int g(int a);\n"
                 "      static int x = 4;\n"
                 "      return a + x;\n"
                 "    endfunction\n"
                 "  end\n"
                 "  initial $display(\"%0d %0d %0d\", g(1), gb.g(1), g.x);\n"
                 "endmodule\n",
                 f),
      "4 5 3\n");
}

TEST(SubroutineNameSearchRun, TheSearchStopsAtTheCallersOwnTop) {
  SimFixture f;
  EXPECT_EQ(
      RunCaptureAllTops("module child;\n  initial #1 $display(\"%0d\", f());\n"
                        "endmodule\n"
                        "module t1;\n  function int f();\n    return 1;\n"
                        "  endfunction\n  initial $display(\"%0d\", f());\n"
                        "endmodule\n"
                        "module t2;\n  function int f();\n    return 2;\n"
                        "  endfunction\n  child c();\nendmodule\n",
                        f),
      "1\n2\n");
}

}  // namespace
