#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_captured_output.h"

using namespace delta;

namespace {

TEST(HierarchicalNameFormat, TopLevelModuleName) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  initial $display(\"%m\");\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip\n");
}

TEST(HierarchicalNameFormat, PercentMConsumesNoArgument) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd42;\n"
      "    $display(\"%m=%0d\", x);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip=42\n");
}

TEST(HierarchicalNameFormat, NestedNamedBlocks) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  initial begin : outer\n"
      "    begin : inner\n"
      "      $display(\"%m\");\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip.outer.inner\n");
}

TEST(HierarchicalNameFormat, SubroutineScopeInHierarchy) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  task show;\n"
      "    $display(\"%m\");\n"
      "  endtask\n"
      "  initial show;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip.show\n");
}

TEST(HierarchicalNameFormat, ATaskCalledFromANamedBlockIsNamedUnderItsModule) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  task show;\n"
                       "    $display(\"%m\");\n"
                       "  endtask\n"
                       "  initial begin : blk\n"
                       "    show;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.show\n");
}

TEST(HierarchicalNameFormat,
     AFunctionCalledFromANamedBlockIsNamedUnderItsModule) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  function void show();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "  initial begin : blk\n"
                       "    show();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.show\n");
}

TEST(HierarchicalNameFormat,
     ABlockInATaskCalledFromANamedBlockIsNamedUnderTheTask) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  task tk;\n"
                       "    begin : tb\n"
                       "      $display(\"%m\");\n"
                       "    end\n"
                       "  endtask\n"
                       "  initial begin : blk\n"
                       "    tk;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.tk.tb\n");
}

TEST(HierarchicalNameFormat, ASubroutineCalledFromATaskIsNamedUnderItsModule) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  task inner;\n"
                       "    $display(\"%m\");\n"
                       "  endtask\n"
                       "  function void fn();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "  task outer;\n"
                       "    inner;\n"
                       "    fn();\n"
                       "  endtask\n"
                       "  initial outer;\n"
                       "endmodule\n",
                       f),
            "chip.inner\nchip.fn\n");
}

TEST(HierarchicalNameFormat,
     AChildTaskCalledByNameFromANamedBlockIsNamedUnderTheChild) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  task show;\n"
                       "    $display(\"%m\");\n"
                       "  endtask\n"
                       "endmodule\n"
                       "module chip;\n"
                       "  leaf u();\n"
                       "  initial begin : blk\n"
                       "    u.show;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.u.show\n");
}

TEST(HierarchicalNameFormat, ATaskOfAGenerateBlockCalledInItIsNamedThroughIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  if (1) begin : g\n"
                       "    task tk;\n"
                       "      $display(\"%m\");\n"
                       "    endtask\n"
                       "    initial tk;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.g.tk\n");
}

TEST(HierarchicalNameFormat,
     ASubroutineCalledFromAGenerateBlockIsNamedWhereItIsDeclared) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  task show;\n"
                       "    $display(\"%m\");\n"
                       "  endtask\n"
                       "endmodule\n"
                       "module t;\n"
                       "  task tk;\n"
                       "    $display(\"%m\");\n"
                       "  endtask\n"
                       "  function void fn();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "  leaf u();\n"
                       "  if (1) begin : g\n"
                       "    initial begin\n"
                       "      tk;\n"
                       "      fn();\n"
                       "      u.show;\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.tk\nt.fn\nt.u.show\n");
}

TEST(HierarchicalNameFormat,
     ASubroutineOfAGenerateBlockCalledThroughItIsNamedThroughIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  if (1) begin : g\n"
                       "    task tk;\n"
                       "      $display(\"%m\");\n"
                       "    endtask\n"
                       "    function void gf();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  end\n"
                       "  for (genvar i = 0; i < 2; i++) begin : l\n"
                       "    task lt;\n"
                       "      $display(\"%m %0d\", i);\n"
                       "    endtask\n"
                       "  end\n"
                       "  initial begin\n"
                       "    g.tk();\n"
                       "    g.gf();\n"
                       "    l[1].lt();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.g.tk\nt.g.gf\nt.l[1].lt 1\n");
}

TEST(HierarchicalNameFormat,
     AnArgumentOfATaskCalledThroughAGenerateBlockIsNamedByItsCaller) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  if (1) begin : g\n"
                       "    task tk(input string s);\n"
                       "      $display(\"%s %m\", s);\n"
                       "    endtask\n"
                       "  end\n"
                       "  initial begin : blk\n"
                       "    g.tk($sformatf(\"%m\"));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.blk t.g.tk\n");
}

TEST(HierarchicalNameFormat, AnArgumentIsNamedByTheScopeThatMakesTheCall) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    function void m(input string s);\n"
                       "      $display(\"%s\", s);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  task tk(input string s);\n"
                       "    $display(\"%s %m\", s);\n"
                       "  endtask\n"
                       "  function string fn(input string s);\n"
                       "    return s;\n"
                       "  endfunction\n"
                       "  task outer;\n"
                       "    tk($sformatf(\"%m\"));\n"
                       "  endtask\n"
                       "  initial begin : blk\n"
                       "    C c;\n"
                       "    c = new;\n"
                       "    tk($sformatf(\"%m\"));\n"
                       "    $display(\"%s\", fn($sformatf(\"%m\")));\n"
                       "    c.m($sformatf(\"%m\"));\n"
                       "    outer;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.blk t.tk\nt.blk\nt.blk\nt.outer t.tk\n");
}

TEST(HierarchicalNameFormat,
     AnArgumentOfASubroutineInAnotherInstanceIsNamedByItsCaller) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  task show(input string s);\n"
                       "    $display(\"%s %m\", s);\n"
                       "  endtask\n"
                       "  function string f(input string s);\n"
                       "    return s;\n"
                       "  endfunction\n"
                       "endmodule\n"
                       "module t;\n"
                       "  leaf u();\n"
                       "  initial begin\n"
                       "    u.show($sformatf(\"%m\"));\n"
                       "    $display(\"%s\", u.f($sformatf(\"%m\")));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t t.u.show\nt\n");
}

TEST(HierarchicalNameFormat,
     AnArgumentOfAnUpwardOrPackageCallIsNamedByItsCaller) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function string pf(input string s);\n"
                       "    return s;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module leaf;\n"
                       "  initial begin\n"
                       "    t.tk($sformatf(\"%m\"));\n"
                       "    $display(\"%s\", pkg::pf($sformatf(\"%m\")));\n"
                       "  end\n"
                       "endmodule\n"
                       "module t;\n"
                       "  task tk(input string s);\n"
                       "    $display(\"%s %m\", s);\n"
                       "  endtask\n"
                       "  leaf u();\n"
                       "endmodule\n",
                       f),
            "t.u t.tk\nt.u\n");
}

TEST(HierarchicalNameFormat,
     AnArgumentOfAnInterfacePortsTaskIsNamedByItsCaller) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc;\n"
                       "  task tk(input string s);\n"
                       "    $display(\"%s %m\", s);\n"
                       "  endtask\n"
                       "endinterface\n"
                       "module m(ifc p);\n"
                       "  initial p.tk($sformatf(\"%m\"));\n"
                       "endmodule\n"
                       "module t;\n"
                       "  ifc i();\n"
                       "  m u(i);\n"
                       "endmodule\n",
                       f),
            "t.u t.i.tk\n");
}

TEST(HierarchicalNameFormat,
     ATaskOfAGenerateBlockCalledFromANestedBlockIsNamedThroughItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  if (1) begin : g\n"
                       "    task tk;\n"
                       "      $display(\"%m\");\n"
                       "    endtask\n"
                       "    if (1) begin : h\n"
                       "      initial tk;\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.g.tk\n");
}

TEST(HierarchicalNameFormat, ChildInstancePathReported) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module leaf;\n"
      "  initial $display(\"%m\");\n"
      "endmodule\n"
      "module chip;\n"
      "  leaf u1();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip.u1\n");
}

TEST(HierarchicalNameFormat, FunctionScopeInHierarchy) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  function int get;\n"
      "    $display(\"%m\");\n"
      "    return 1;\n"
      "  endfunction\n"
      "  int y;\n"
      "  initial y = get();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip.get\n");
}

TEST(HierarchicalNameFormat, FunctionNamedBlockInHierarchy) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  function void f;\n"
      "    begin : b\n"
      "      $display(\"%m\");\n"
      "    end\n"
      "  endfunction\n"
      "  initial f();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip.f.b\n");
}

TEST(HierarchicalNameFormat, LabeledStatementScope) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  initial lbl: $display(\"%m\");\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip.lbl\n");
}

TEST(HierarchicalNameFormat, LabeledLoopEnclosesCall) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  initial begin\n"
      "    lp: repeat (1) $display(\"%m\");\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip.lp\n");
}

TEST(HierarchicalNameFormat, UppercaseFormInWriteTask) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  initial $write(\"%M\\n\");\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip\n");
}

TEST(HierarchicalNameFormat, BinaryRadixTaskPositionUnaffected) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  initial $displayb(\"%m\");\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip\n");
}

TEST(HierarchicalNameFormat, StrobedTaskPosition) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module chip;\n"
      "  initial $strobe(\"%m\");\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip\n");
}

TEST(HierarchicalNameFormat, SubroutineWithinInstanceComposesPath) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module leaf;\n"
      "  task show;\n"
      "    $display(\"%m\");\n"
      "  endtask\n"
      "  initial show;\n"
      "endmodule\n"
      "module chip;\n"
      "  leaf u1();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(), "chip.u1.show\n");
}

TEST(HierarchicalNameFormat, InstanceInAGenerateBlockIsNamedThroughIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("program p(input var int v);\n"
                       "  initial #1 $display(\"%m\");\n"
                       "endprogram\n"
                       "module top;\n"
                       "  int arr[2];\n"
                       "  for (genvar i = 0; i < 2; i++) begin : g\n"
                       "    p pi(arr[i]);\n"
                       "  end\n"
                       "  if (1) begin : c\n"
                       "    p mc(arr[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "top.g[0].pi\ntop.g[1].pi\ntop.c.mc\n");
  SimFixture g;
  EXPECT_EQ(RunCapture("module leaf; initial $display(\"%m\"); endmodule\n"
                       "module mid;\n"
                       "  leaf l();\n"
                       "  for (genvar j = 0; j < 2; j++) begin : h\n"
                       "    leaf l2();\n"
                       "  end\n"
                       "endmodule\n"
                       "module top;\n"
                       "  for (genvar i = 0; i < 1; i++) begin : g\n"
                       "    if (1) begin : c\n"
                       "      mid m();\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       g),
            "top.g[0].c.m.l\ntop.g[0].c.m.h[0].l2\ntop.g[0].c.m.h[1].l2\n");
}

TEST(HierarchicalNameFormat, ElementOfAnArrayOfInstancesIsNamedByItsIndex) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf; initial $display(\"%m\"); endmodule\n"
                       "module top;\n"
                       "  leaf u[1:0]();\n"
                       "endmodule\n",
                       f),
            "top.u[0]\ntop.u[1]\n");
}

TEST(HierarchicalNameFormat, StaticInitializerNamesItsInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  string s = $sformatf(\"%m\");\n"
                       "  initial #1 $display(\"%s\", s);\n"
                       "endmodule\n"
                       "module mid;\n"
                       "  leaf u2();\n"
                       "endmodule\n"
                       "module top;\n"
                       "  mid u1();\n"
                       "endmodule\n",
                       f),
            "top.u1.u2\n");
}

TEST(HierarchicalNameFormat,
     AVariableInAGenerateBlockIsNamedThroughItInItsInitializer) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  if (1) begin : g\n"
                       "    string s = $sformatf(\"%m\");\n"
                       "    initial #6 $display(\"%s\", s);\n"
                       "  end\n"
                       "endmodule\n"
                       "module t;\n"
                       "  if (1) begin : g\n"
                       "    string s = $sformatf(\"%m\");\n"
                       "    initial #1 $display(\"%s\", s);\n"
                       "    if (1) begin : h\n"
                       "      string s = $sformatf(\"%m\");\n"
                       "      initial #2 $display(\"%s\", s);\n"
                       "    end\n"
                       "  end\n"
                       "  for (genvar i = 0; i < 2; i++) begin : l\n"
                       "    string s = $sformatf(\"%m\");\n"
                       "    initial #(3 + i) $display(\"%s\", s);\n"
                       "  end\n"
                       "  case (1)\n"
                       "    1: begin : c\n"
                       "      string s = $sformatf(\"%m\");\n"
                       "      initial #5 $display(\"%s\", s);\n"
                       "    end\n"
                       "  endcase\n"
                       "  leaf u();\n"
                       "endmodule\n",
                       f),
            "t.g\nt.g.h\nt.l[0]\nt.l[1]\nt.c\nt.u.g\n");
}

TEST(HierarchicalNameFormat,
     DISABLED_AVariableInAnUnnamedGenerateBlockIsNamedByTheBlocksExternalName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  if (1) begin\n"
                       "    string s = $sformatf(\"%m\");\n"
                       "    initial #1 $display(\"%s\", s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.genblk1\n");
}

TEST(HierarchicalNameFormat,
     AVariableInAGenerateBlockOfAnInterfaceOrProgramIsNamedThroughIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc;\n"
                       "  if (1) begin : g\n"
                       "    string s = $sformatf(\"%m\");\n"
                       "    initial #1 $display(\"%s\", s);\n"
                       "  end\n"
                       "endinterface\n"
                       "program p;\n"
                       "  if (1) begin : g\n"
                       "    string s = $sformatf(\"%m\");\n"
                       "    initial #2 $display(\"%s\", s);\n"
                       "  end\n"
                       "endprogram\n"
                       "module t;\n"
                       "  ifc i();\n"
                       "  p q();\n"
                       "endmodule\n",
                       f),
            "t.i.g\nt.q.g\n");
}

TEST(HierarchicalNameFormat,
     AVariableInAGenerateBlockOfACheckerIsNamedThroughIt) {
  SimFixture f;
  EXPECT_EQ(RunCaptureThroughFinals(ElaborateSrc,
                                    "checker chk;\n"
                                    "  if (1) begin : g\n"
                                    "    string s = $sformatf(\"%m\");\n"
                                    "    final $display(\"%s\", s);\n"
                                    "  end\n"
                                    "endchecker\n"
                                    "module t;\n"
                                    "  chk c();\n"
                                    "endmodule\n",
                                    f),
            "t.c.g\n");
}

TEST(HierarchicalNameFormat,
     AnInitializerWaitingForTheDesignInAGenerateBlockIsNamedThroughIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  function string tail();\n"
                       "    return \"!\";\n"
                       "  endfunction\n"
                       "  if (1) begin : g\n"
                       "    string s = {$sformatf(\"%m\"), tail()};\n"
                       "    initial #1 $display(\"%s\", s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.g!\n");
}

TEST(HierarchicalNameFormat,
     AnAutomaticVariableOfATaskIsNamedByTheTaskInItsInitializer) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  task tk;\n"
                       "    automatic string s = $sformatf(\"%m\");\n"
                       "    $display(\"%s\", s);\n"
                       "  endtask\n"
                       "  initial tk();\n"
                       "endmodule\n",
                       f),
            "t.tk\n");
}

TEST(HierarchicalNameFormat,
     AStaticVariableOfASubroutineIsNamedByItInItsInitializer) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  task tk;\n"
                       "    static string s = $sformatf(\"%m\");\n"
                       "    $display(\"%s\", s);\n"
                       "  endtask\n"
                       "  task automatic ta;\n"
                       "    static string s = $sformatf(\"%m\");\n"
                       "    $display(\"%s\", s);\n"
                       "  endtask\n"
                       "  function string fn();\n"
                       "    static string s = $sformatf(\"%m\");\n"
                       "    return s;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    tk();\n"
                       "    ta();\n"
                       "    $display(\"%s\", fn());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.tk\nt.ta\nt.fn\n");
}

TEST(HierarchicalNameFormat,
     AStaticVariableOfASubroutineInEachScopeIsNamedThroughItsScope) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  task tk;\n"
                       "    static string s = $sformatf(\"%m\");\n"
                       "    $display(\"%s\", s);\n"
                       "  endtask\n"
                       "  initial #1 tk();\n"
                       "endmodule\n"
                       "program p;\n"
                       "  task tk;\n"
                       "    static string s = $sformatf(\"%m\");\n"
                       "    $display(\"%s\", s);\n"
                       "  endtask\n"
                       "  initial #4 tk();\n"
                       "endprogram\n"
                       "interface ifc;\n"
                       "  task tk;\n"
                       "    static string s = $sformatf(\"%m\");\n"
                       "    $display(\"%s\", s);\n"
                       "  endtask\n"
                       "endinterface\n"
                       "module t;\n"
                       "  if (1) begin : g\n"
                       "    task tk;\n"
                       "      static string s = $sformatf(\"%m\");\n"
                       "      $display(\"%s\", s);\n"
                       "    endtask\n"
                       "    initial #2 tk();\n"
                       "  end\n"
                       "  leaf u();\n"
                       "  p q();\n"
                       "  ifc i();\n"
                       "  initial #3 i.tk();\n"
                       "endmodule\n",
                       f),
            "t.u.tk\nt.g.tk\nt.i.tk\nt.q.tk\n");
}

TEST(HierarchicalNameFormat,
     AStaticVariableOfAProceduresBlockIsNamedThroughItInItsInitializer) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  initial begin : b\n"
                       "    static string s = $sformatf(\"%m\");\n"
                       "    $display(\"%s\", s);\n"
                       "    begin : c\n"
                       "      static string s = $sformatf(\"%m\");\n"
                       "      $display(\"%s\", s);\n"
                       "    end\n"
                       "  end\n"
                       "  initial #1 begin\n"
                       "    l: if (1) begin\n"
                       "      static string s = $sformatf(\"%m\");\n"
                       "      $display(\"%s\", s);\n"
                       "    end\n"
                       "  end\n"
                       "  initial #2 fork : fk\n"
                       "    static string s = $sformatf(\"%m\");\n"
                       "    $display(\"%s\", s);\n"
                       "  join\n"
                       "endmodule\n",
                       f),
            "t.b\nt.b.c\nt.l\nt.fk\n");
}

TEST(HierarchicalNameFormat,
     AStaticVariableOfABlockInATaskIsNamedThroughBothInItsInitializer) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  task tk;\n"
                       "    begin : b\n"
                       "      static string s = $sformatf(\"%m\");\n"
                       "      $display(\"%s\", s);\n"
                       "    end\n"
                       "    begin\n"
                       "      static string s = $sformatf(\"%m\");\n"
                       "      $display(\"%s\", s);\n"
                       "    end\n"
                       "    fork : fk\n"
                       "      static string s = $sformatf(\"%m\");\n"
                       "      $display(\"%s\", s);\n"
                       "    join\n"
                       "  endtask\n"
                       "  task tl;\n"
                       "    l: if (1) begin\n"
                       "      static string s = $sformatf(\"%m\");\n"
                       "      $display(\"%s\", s);\n"
                       "    end\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    tk();\n"
                       "    tl();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t.tk.b\nt.tk\nt.tk.fk\nt.tl.l\n");
}

TEST(HierarchicalNameFormat,
     DISABLED_AnUnnamedForkInsideANamedBlockNamesTheBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial begin : b\n"
                       "    fork\n"
                       "      $display(\"%m\");\n"
                       "    join\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.b\n");
}

TEST(HierarchicalNameFormat, DISABLED_ANamedForkWithJoinNamesTheFork) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial begin\n"
                       "    fork : f\n"
                       "      $display(\"%m\");\n"
                       "    join\n"
                       "    #1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.f\n");
}

TEST(HierarchicalNameFormat, DISABLED_ANamedForkWithJoinAnyNamesTheFork) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial begin\n"
                       "    fork : f\n"
                       "      $display(\"%m\");\n"
                       "    join_any\n"
                       "    #1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.f\n");
}

TEST(HierarchicalNameFormat, DISABLED_ANamedForkWithJoinNoneNamesTheFork) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial begin\n"
                       "    fork : f\n"
                       "      $display(\"%m\");\n"
                       "    join_none\n"
                       "    #1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.f\n");
}

TEST(HierarchicalNameFormat, DISABLED_ANamedBlockInsideANamedForkNamesBoth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial fork : f\n"
                       "    begin : b\n"
                       "      $display(\"%m\");\n"
                       "    end\n"
                       "  join\n"
                       "endmodule\n",
                       f),
            "chip.f.b\n");
}

TEST(HierarchicalNameFormat, DISABLED_AnUnnamedForkInsideATaskNamesTheTask) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  task tk;\n"
                       "    fork\n"
                       "      $display(\"%m\");\n"
                       "    join\n"
                       "  endtask\n"
                       "  initial tk;\n"
                       "endmodule\n",
                       f),
            "chip.tk\n");
}

TEST(HierarchicalNameFormat,
     DISABLED_AForkJoinNoneInsideAFunctionNamesTheFunction) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  function void fn();\n"
                       "    fork\n"
                       "      $display(\"%m\");\n"
                       "    join_none\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    fn();\n"
                       "    #1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.fn\n");
}

TEST(HierarchicalNameFormat, AForkInAProcedureOfAModuleNamesTheEnclosingScope) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  logic go = 0;\n"
                       "  always @(go) fork\n"
                       "    $display(\"%m\");\n"
                       "  join\n"
                       "  initial #1 go = 1;\n"
                       "endmodule\n",
                       f),
            "chip\n");
}

TEST(HierarchicalNameFormat,
     AForkInAProcedureOfAnInterfaceNamesTheEnclosingScope) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc;\n"
                       "  logic go = 0;\n"
                       "  always @(go) fork\n"
                       "    $display(\"%m\");\n"
                       "  join\n"
                       "  initial #1 go = 1;\n"
                       "endinterface\n"
                       "module chip;\n"
                       "  ifc u();\n"
                       "endmodule\n",
                       f),
            "chip.u\n");
}

TEST(HierarchicalNameFormat,
     AForkInAProcedureOfAProgramNamesTheEnclosingScope) {
  SimFixture f;
  EXPECT_EQ(RunCapture("program prg;\n"
                       "  initial fork\n"
                       "    $display(\"%m\");\n"
                       "  join\n"
                       "endprogram\n"
                       "module chip;\n"
                       "  prg u();\n"
                       "endmodule\n",
                       f),
            "chip.u\n");
}

TEST(HierarchicalNameFormat,
     AForkInAProcedureOfAGenerateBlockNamesTheEnclosingScope) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  if (1) begin : g\n"
                       "    logic go = 0;\n"
                       "    always @(go) fork\n"
                       "      $display(\"%m\");\n"
                       "    join\n"
                       "    initial #1 go = 1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.g\n");
}

TEST(HierarchicalNameFormat, ALabelledImmediateAssertionInAForkNamesTheLabel) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial fork\n"
                       "    a1: assert (1) $display(\"%m\");\n"
                       "  join\n"
                       "endmodule\n",
                       f),
            "chip.a1\n");
}

TEST(HierarchicalNameFormat, TheSameStatementsInABeginEndNameTheBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial begin : b\n"
                       "    begin\n"
                       "      $display(\"%m\");\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.b\n");
}

TEST(HierarchicalNameFormat,
     DISABLED_APackageFunctionNamesThePackageAndTheFunction) {
  SimFixture f;
  std::string out = RunCapture(
      "package pkg;\n"
      "  function void pf();\n"
      "    $display(\"%m\");\n"
      "  endfunction\n"
      "endpackage\n"
      "module chip;\n"
      "  initial pkg::pf();\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("pkg"), std::string::npos) << out;
  EXPECT_NE(out.find("pf"), std::string::npos) << out;
}

TEST(HierarchicalNameFormat, DISABLED_AClassMethodNamesTheClassAndTheMethod) {
  SimFixture f;
  std::string out = RunCapture(
      "module chip;\n"
      "  class C;\n"
      "    static function void cm();\n"
      "      $display(\"%m\");\n"
      "    endfunction\n"
      "  endclass\n"
      "  initial C::cm();\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find('C'), std::string::npos) << out;
  EXPECT_NE(out.find("cm"), std::string::npos) << out;
}

}  // namespace
