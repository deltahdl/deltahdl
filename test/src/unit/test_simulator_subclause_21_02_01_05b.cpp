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
