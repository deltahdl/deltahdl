#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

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

TEST(HierarchicalNameFormat, AnUnnamedForkInsideANamedBlockNamesTheBlock) {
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

TEST(HierarchicalNameFormat, ANamedForkWithJoinNamesTheFork) {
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

TEST(HierarchicalNameFormat, ANamedForkWithJoinAnyNamesTheFork) {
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

TEST(HierarchicalNameFormat, ANamedForkWithJoinNoneNamesTheFork) {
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

TEST(HierarchicalNameFormat, ANamedBlockInsideANamedForkNamesBoth) {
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

TEST(HierarchicalNameFormat, AnUnnamedForkInsideATaskNamesTheTask) {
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

TEST(HierarchicalNameFormat, AForkJoinNoneInsideAFunctionNamesTheFunction) {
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

TEST(HierarchicalNameFormat, APackageFunctionNamesThePackageAndTheFunction) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pkg;\n"
                       "  function void pf();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module chip;\n"
                       "  initial pkg::pf();\n"
                       "endmodule\n",
                       f),
            "pkg::pf\n");
}

TEST(HierarchicalNameFormat, AClassMethodNamesTheClassAndTheMethod) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  class C;\n"
                       "    static function void cm();\n"
                       "      $display(\"%m\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  initial C::cm();\n"
                       "endmodule\n",
                       f),
            "chip.C::cm\n");
}

TEST(HierarchicalNameFormat,
     AnUnnamedForkOfEachJoinInsideANamedBlockNamesTheBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial begin : b\n"
                       "    fork\n"
                       "      $display(\"1 %m\");\n"
                       "    join\n"
                       "    fork\n"
                       "      $display(\"2 %m\");\n"
                       "    join_any\n"
                       "    fork\n"
                       "      #2 $display(\"3 %m\");\n"
                       "    join_none\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 chip.b\n2 chip.b\n3 chip.b\n");
}

TEST(HierarchicalNameFormat, ANamedForkInEachPlaceNamesTheForkUnderThatPlace) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc;\n"
                       "  initial #1 fork : f\n"
                       "    $display(\"%m\");\n"
                       "  join\n"
                       "endinterface\n"
                       "program prg;\n"
                       "  initial #3 fork : f\n"
                       "    $display(\"%m\");\n"
                       "  join\n"
                       "endprogram\n"
                       "module chip;\n"
                       "  ifc u();\n"
                       "  prg p();\n"
                       "  if (1) begin : g\n"
                       "    initial #2 fork : f\n"
                       "      $display(\"%m\");\n"
                       "    join\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.u.f\nchip.g.f\nchip.p.f\n");
}

TEST(HierarchicalNameFormat, AForkNestedInANamedForkNamesEachEnclosingFork) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial fork : f1\n"
                       "    fork : f2\n"
                       "      $display(\"%m\");\n"
                       "    join\n"
                       "    fork\n"
                       "      #1 $display(\"%m\");\n"
                       "    join\n"
                       "  join\n"
                       "endmodule\n",
                       f),
            "chip.f1.f2\nchip.f1\n");
}

TEST(HierarchicalNameFormat, ASubroutineCalledInAForkIsNamedByItselfAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  task tk;\n"
                       "    $display(\"%m\");\n"
                       "  endtask\n"
                       "  function void fn();\n"
                       "    $display(\"%m\");\n"
                       "  endfunction\n"
                       "  initial begin : b\n"
                       "    fork : f\n"
                       "      tk();\n"
                       "      #1 fn();\n"
                       "    join\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.tk\nchip.fn\n");
}

TEST(HierarchicalNameFormat,
     AForkInATaskCalledFromANamedBlockOrAForkNamesTheTask) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  task tk;\n"
                       "    fork\n"
                       "      $display(\"1 %m\");\n"
                       "    join\n"
                       "    fork : g\n"
                       "      $display(\"2 %m\");\n"
                       "    join\n"
                       "  endtask\n"
                       "  initial begin : b\n"
                       "    tk();\n"
                       "    fork : f\n"
                       "      tk();\n"
                       "    join\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 chip.tk\n2 chip.tk.g\n1 chip.tk\n2 chip.tk.g\n");
}

TEST(HierarchicalNameFormat,
     ANamedForkJoinNoneInAFunctionNamesTheFunctionAndTheFork) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  function void fn();\n"
                       "    fork : g\n"
                       "      automatic string s = $sformatf(\"%m\");\n"
                       "      $display(\"%s %m\", s);\n"
                       "    join_none\n"
                       "  endfunction\n"
                       "  initial begin : b\n"
                       "    fn();\n"
                       "    #1;\n"
                       "    fork : f\n"
                       "      fn();\n"
                       "    join\n"
                       "    #1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "chip.fn.g chip.fn.g\nchip.fn.g chip.fn.g\n");
}

TEST(HierarchicalNameFormat, AStrobeOrMonitorInANamedForkNamesTheFork) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  int x = 5;\n"
                       "  initial fork : f\n"
                       "    $strobe(\"1 %m\");\n"
                       "    #1 $monitor(\"2 %m %0d\", x);\n"
                       "  join\n"
                       "endmodule\n",
                       f),
            "1 chip.f\n2 chip.f 5\n");
}

TEST(HierarchicalNameFormat,
     ALabelledImmediateOrDeferredAssertionInANamedForkNamesBoth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module chip;\n"
                       "  initial fork : f\n"
                       "    a1: assert (1) $display(\"%m\");\n"
                       "    a2: assert #0 (1) $display(\"%m\");\n"
                       "    a3: assert final (1) $display(\"%m\");\n"
                       "  join\n"
                       "endmodule\n",
                       f),
            "chip.f.a1\nchip.f.a2\nchip.f.a3\n");
}

TEST(HierarchicalNameFormat,
     ALabelledConcurrentAssertionInAForkNamesTheEnclosingNames) {
  SimFixture f;
  std::string out = RunCapture(
      "module chip;\n"
      "  logic clk = 0;\n"
      "  logic a = 1;\n"
      "  always #5 clk = ~clk;\n"
      "  always @(posedge clk) begin : fb\n"
      "    fork\n"
      "      fa: assert property (@(posedge clk) a)\n"
      "        else $display(\"%m %0d\", $time);\n"
      "    join\n"
      "  end\n"
      "  always @(posedge clk) fork : fk\n"
      "    ka: assert property (@(posedge clk) a)\n"
      "      else $display(\"%m %0d\", $time);\n"
      "  join\n"
      "  initial begin\n"
      "    #10 a = 0;\n"
      "    #10 a = 1;\n"
      "    #20 $finish;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("chip.fb.fa 15\n"), std::string::npos) << out;
  EXPECT_NE(out.find("chip.fk.ka 15\n"), std::string::npos) << out;
  EXPECT_EQ(out.find("chip.fa "), std::string::npos) << out;
  EXPECT_EQ(out.find("chip.ka "), std::string::npos) << out;
}

}  // namespace
