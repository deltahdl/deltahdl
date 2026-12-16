#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr const char* kTwoBins =
    "    cp: coverpoint v { bins a = {1}; bins b = {2}; }\n"
    "  endgroup\n";

std::string CleanRun(const std::string& src) {
  SimFixture f;
  std::string out = RunCapture(src, f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  return out;
}

TEST(CovergroupInstanceSim, ClockingEventSamplesEachEdge) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  logic clk = 0, a = 1;\n"
          "  bit a_d1 = 0;\n"
          "  always #5 clk = ~clk;\n"
          "  always_ff @(posedge clk) a_d1 <= a;\n"
          "  covergroup cg @(posedge clk);\n"
          "    cp: coverpoint a { bins lo = {1'b0}; bins hi = {1'b1}; }\n"
          "    cpd: coverpoint a_d1 { bins lo = {1'b0}; bins hi = {1'b1}; }\n"
          "    option.per_instance = 1;\n"
          "  endgroup\n"
          "  cg cg_1 = new();\n"
          "  initial begin\n"
          "    #12 a = 0; #20 a = 1; #20;\n"
          "    $display(\"cov=%0d\", $rtoi(cg_1.get_inst_coverage()));\n"
          "    $finish;\n"
          "  end\n"
          "endmodule\n",
          f),
      "cov=100\n$finish at time 52\n");
}

TEST(CovergroupInstanceSim, FormalDefaultUsedWithoutActual) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [3:0] v; int n, t;\n"
                 "  covergroup cg (int hi = 5);\n"
                 "    coverpoint v { bins b = {[0:hi]}; bins c = {15}; }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  initial begin\n"
                 "    v = 4; c.sample();\n"
                 "    void'(c.get_inst_coverage(n, t));\n"
                 "    $display(\"n=%0d t=%0d\", n, t);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "n=1 t=2\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, RefFormalSamplesActualAtEachSample) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  int va; int n, t;\n"
                       "  covergroup cg (ref int x);\n"
                       "    coverpoint x { bins b = {7}; bins z = {1}; }\n"
                       "  endgroup\n"
                       "  cg c = new(va);\n"
                       "  initial begin\n"
                       "    va = 7; c.sample();\n"
                       "    void'(c.get_inst_coverage(n, t));\n"
                       "    $display(\"n=%0d t=%0d\", n, t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=1 t=2\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, ProceduralNewBuildsInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v;\n"
                       "  covergroup cg; coverpoint v { bins lo = {0}; bins hi "
                       "= {3}; } endgroup\n"
                       "  cg c;\n"
                       "  initial begin c = new; v = 0; c.sample(); "
                       "$display(\"cov=%0.2f\", c.get_inst_coverage()); end\n"
                       "endmodule\n",
                       f),
            "cov=50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, ImportedPackageCovergroupBuildsInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  bit [1:0] pv;\n"
                       "  covergroup pcg; coverpoint pv { bins lo = {0}; bins "
                       "hi = {3}; bins z = {2}; } endgroup\n"
                       "endpackage\n"
                       "module top;\n"
                       "  import p::*;\n"
                       "  pcg c = new; int n, t;\n"
                       "  initial begin pv = 0; c.sample(); "
                       "void'(c.get_inst_coverage(n, t)); "
                       "$display(\"n=%0d t=%0d\", n, t); end\n"
                       "endmodule\n",
                       f),
            "n=1 t=3\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim,
     PackageCovergroupByScopeOrNamedImportBuildsInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  bit [1:0] pv;\n"
                       "  covergroup pcg; coverpoint pv { bins lo = {0}; bins "
                       "hi = {3}; } endgroup\n"
                       "endpackage\n"
                       "module top;\n"
                       "  p::pcg c = new;\n"
                       "  import p::pv; import p::pcg;\n"
                       "  pcg d = new; int n, t;\n"
                       "  initial begin pv = 3; c.sample(); d.sample(); "
                       "void'(c.get_inst_coverage(n, t)); "
                       "$write(\"n=%0d t=%0d \", n, t); "
                       "void'(d.get_inst_coverage(n, t)); "
                       "$display(\"n=%0d t=%0d\", n, t); end\n"
                       "endmodule\n",
                       f),
            "n=1 t=2 n=1 t=2\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, BeginBlockEventSamplesAsTaskStarts) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v; int n, t;\n"
                       "  task tk; v = 3; endtask\n"
                       "  covergroup cg @@(begin tk);\n"
                       "    coverpoint v { bins lo = {0}; bins z = {2}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin v = 0; tk(); "
                       "void'(c.get_inst_coverage(n, t)); "
                       "$display(\"n=%0d t=%0d\", n, t); end\n"
                       "endmodule\n",
                       f),
            "n=1 t=2\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, OrJoinedBlockEventsSampleFunctionEndAndBlockBegin) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] v; int n, t;\n"
                 "  function void fn; v = 3; endfunction\n"
                 "  covergroup cg @@(end fn or begin blk);\n"
                 "    coverpoint v { bins one = {1}; bins three = {3}; }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  initial begin v = 0; fn(); v = 1;\n"
                 "    begin : blk v = 2; end\n"
                 "    void'(c.get_inst_coverage(n, t));\n"
                 "    $display(\"n=%0d t=%0d\", n, t);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "n=2 t=2\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, BlockEventSamplesOnlyTheInstanceRunningTheTask) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m #(bit GO = 0);\n"
                       "  bit [1:0] v;\n"
                       "  task tk; endtask\n"
                       "  covergroup cg @@(begin tk);\n"
                       "    coverpoint v { bins lo = {0}; bins hi = {3}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial if (GO) tk();\n"
                       "endmodule\n"
                       "module top;\n"
                       "  m #(1) u1(); m u2();\n"
                       "  initial #1 $display(\"%0.2f %0.2f\", "
                       "u1.c.get_inst_coverage(), u2.c.get_inst_coverage());\n"
                       "endmodule\n",
                       f),
            "50.00 0.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, RebuiltInstanceSamplesOncePerBlockEvent) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v; int n, t;\n"
                       "  task go; endtask\n"
                       "  covergroup cg @@(end go);\n"
                       "    option.at_least = 2;\n"
                       "    coverpoint v { bins b = {2}; bins e = {1}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin c = new; v = 2; go();\n"
                       "    void'(c.get_inst_coverage(n, t));\n"
                       "    $display(\"n=%0d t=%0d\", n, t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=0 t=2\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, DisabledBlockTaskOrForkTriggersNoEndEvent) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v; int n, t;\n"
                       "  task tk; v = 2; disable tk; v = 0; endtask\n"
                       "  covergroup cg @@(end blk or end tk or end fk);\n"
                       "    coverpoint v { bins b[] = {[0:3]}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    for (int i = 0; i < 2; i++) begin : blk\n"
                       "      v = i; if (i == 0) disable blk;\n"
                       "    end\n"
                       "    tk();\n"
                       "    fork : fk begin v = 3; disable fk; end join\n"
                       "    void'(c.get_inst_coverage(n, t));\n"
                       "    $display(\"n=%0d t=%0d\", n, t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=1 t=4\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, CopiedHandleAndFormalReachTheInstance) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] v;\n"
                 "  covergroup cg;\n"
                 "    coverpoint v { bins a = {1}; bins b = {2}; }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  cg d;\n"
                 "  function void f(cg h); h.sample(); endfunction\n"
                 "  initial begin\n"
                 "    v = 1; d = c; d.sample();\n"
                 "    $write(\"copy=%0.2f \", c.get_inst_coverage());\n"
                 "    v = 2; f(c);\n"
                 "    $display(\"formal=%0.2f\", c.get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "copy=50.00 formal=100.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, SecondNewLeavesTheCopiedInstance) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] v;\n"
                 "  covergroup cg;\n"
                 "    coverpoint v { bins a = {1}; bins b = {2}; }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  cg d;\n"
                 "  initial begin\n"
                 "    v = 1; c.sample(); d = c; c = new; v = 2; c.sample();\n"
                 "    $display(\"%0.2f %0.2f\", d.get_inst_coverage(),\n"
                 "             c.get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "50.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, StrobedCovergroupSamplesInPostponedRegion) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit clk; bit [1:0] v;\n"
                 "  covergroup cg @(posedge clk);\n"
                 "    type_option.strobe = 1;\n"
                 "    coverpoint v { bins b = {2}; bins c = {3}; }\n"
                 "  endgroup\n"
                 "  covergroup cg2 @(posedge clk);\n"
                 "    coverpoint v { bins b = {2}; bins c = {3}; }\n"
                 "  endgroup\n"
                 "  cg c = new; cg2 c2 = new;\n"
                 "  initial begin\n"
                 "    v = 1; #1 clk = 1; #0 v = 2;\n"
                 "    #1 $display(\"%0.2f %0.2f\", c.get_inst_coverage(),\n"
                 "                c2.get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "50.00 0.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, StrobedCovergroupSamplesOncePerTimeSlot) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit clk; bit [1:0] v; int n, t;\n"
                 "  covergroup cg @(clk);\n"
                 "    type_option.strobe = 1;\n"
                 "    coverpoint v { bins b[] = {[0:3]}; }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  initial begin\n"
                 "    #1 clk = 1; v = 1; #0 clk = 0; v = 2; #0 clk = 1;\n"
                 "    v = 3;\n"
                 "    #1 void'(c.get_inst_coverage(n, t));\n"
                 "    $display(\"n=%0d t=%0d\", n, t);\n"
                 "    v = 0; c.sample(); void'(c.get_inst_coverage(n, t));\n"
                 "    $display(\"n=%0d t=%0d\", n, t);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "n=1 t=4\nn=2 t=4\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, StrobedEmbeddedCovergroupSamplesInPostponedRegion) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit clk;\n"
                       "  class C;\n"
                       "    bit [1:0] x;\n"
                       "    covergroup cg @(posedge clk);\n"
                       "      type_option.strobe = 1;\n"
                       "      coverpoint x { bins b = {2}; bins c = {3}; }\n"
                       "    endgroup\n"
                       "    function new(); cg = new; endfunction\n"
                       "  endclass\n"
                       "  C o;\n"
                       "  initial begin\n"
                       "    o = new; o.x = 1; #1 clk = 1; #0 o.x = 2;\n"
                       "    #1 $display(\"%0.2f\", o.cg.get_inst_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, ArrayElementHoldsTheInstanceNewBuilds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] v;\n"
                 "  covergroup cg;\n"
                 "    coverpoint v { bins a = {1}; bins b = {2}; }\n"
                 "  endgroup\n"
                 "  cg arr[2];\n"
                 "  initial begin\n"
                 "    arr[0] = new; arr[1] = new; v = 1; arr[1].sample();\n"
                 "    $display(\"%0.2f %0.2f\", arr[0].get_inst_coverage(),\n"
                 "             arr[1].get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, ClassPropertyHoldsTheInstanceNewBuilds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk;\n"
                 "  covergroup pcg with function sample(int a);\n"
                 "    coverpoint a { bins one = {1}; bins two = {2}; }\n"
                 "  endgroup\n"
                 "endpackage\n"
                 "module top;\n"
                 "  bit [1:0] v;\n"
                 "  covergroup cg;\n"
                 "    coverpoint v { bins a = {1}; bins b = {2}; }\n"
                 "  endgroup\n"
                 "  class K;\n"
                 "    cg p;\n"
                 "    pk::pcg q;\n"
                 "    function new(); p = new; q = new; endfunction\n"
                 "  endclass\n"
                 "  K k;\n"
                 "  initial begin\n"
                 "    k = new; v = 2; k.p.sample(); k.q.sample(1);\n"
                 "    $display(\"%0.2f %0.2f\", k.p.get_inst_coverage(),\n"
                 "             k.q.get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "50.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, StaticPropertyHoldsTheInstanceNewBuilds) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v;\n"
                       "  covergroup cg;\n"
                       "    coverpoint v { bins a = {1}; bins b = {2}; }\n"
                       "  endgroup\n"
                       "  class K; static cg s; endclass\n"
                       "  initial begin\n"
                       "    K::s = new; v = 1; K::s.sample();\n"
                       "    $display(\"%0.2f\", K::s.get_inst_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, AutomaticLocalHoldsTheInstanceNewBuilds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] v;\n"
                 "  covergroup cg;\n"
                 "    coverpoint v { bins a = {1}; bins b = {2}; }\n"
                 "  endgroup\n"
                 "  function automatic real f();\n"
                 "    cg l = new;\n"
                 "    l.sample();\n"
                 "    return l.get_inst_coverage();\n"
                 "  endfunction\n"
                 "  task automatic t();\n"
                 "    cg l = new;\n"
                 "    v = 1; l.sample();\n"
                 "    $write(\"%0.2f \", l.get_inst_coverage());\n"
                 "  endtask\n"
                 "  initial begin\n"
                 "    automatic cg l = new;\n"
                 "    v = 2; l.sample();\n"
                 "    $write(\"%0.2f %0.2f \", f(), l.get_inst_coverage());\n"
                 "    t(); $display;\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "50.00 50.00 50.00 \n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, CompletedNamedForkTriggersItsEndEvent) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v; int n, t;\n"
                       "  covergroup cg @@(end fk);\n"
                       "    coverpoint v { bins b[] = {[0:3]}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    fork : fk v = 2; #1 v = 3; join\n"
                       "    void'(c.get_inst_coverage(n, t));\n"
                       "    $display(\"n=%0d t=%0d\", n, t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=1 t=4\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, InheritedPropertyAndModuleVariableTakeNew) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] v;\n"
                 "  covergroup cg;\n"
                 "    coverpoint v { bins a = {1}; bins b = {2}; }\n"
                 "  endgroup\n"
                 "  cg m;\n"
                 "  class B; cg p; endclass\n"
                 "  class D extends B;\n"
                 "    function new(); p = new; m = new; endfunction\n"
                 "  endclass\n"
                 "  D d;\n"
                 "  initial begin\n"
                 "    d = new; v = 1; d.p.sample(); v = 2; m.sample();\n"
                 "    $display(\"%0.2f %0.2f\", d.p.get_inst_coverage(),\n"
                 "             m.get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "50.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim,
     APackageCovergroupPropertyInitializedByNewHasAnInstance) {
  SimFixture f;
  auto out = RunCapture(
      "package pk;\n"
      "  covergroup cg with function sample(bit [1:0] x);\n"
      "    cp: coverpoint x;\n"
      "  endgroup\n"
      "endpackage\n"
      "import pk::*;\n"
      "class H;\n"
      "  cg g = new;\n"
      "  cg h;\n"
      "  function new(); h = new; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  initial begin\n"
      "    automatic H a = new;\n"
      "    a.g.sample(0); a.h.sample(0);\n"
      "    $display(\"%0.2f %0.2f\", a.g.get_inst_coverage(), "
      "a.h.get_inst_coverage());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "25.00 25.00\n");
}

TEST(CovergroupInstanceSim, ACompilationUnitCovergroupTypeHasInstances) {
  SimFixture f;
  auto out = RunCapture(
      "covergroup ucg with function sample(bit [1:0] x);\n"
      "  coverpoint x;\n"
      "endgroup\n"
      "class H;\n"
      "  ucg p;\n"
      "  function new(); p = new; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  ucg c = new;\n"
      "  initial begin\n"
      "    automatic H h = new;\n"
      "    automatic ucg l = new;\n"
      "    c.sample(1);\n"
      "    h.p.sample(1); h.p.sample(2);\n"
      "    l.sample(0); l.sample(1); l.sample(2);\n"
      "    $display(\"%0.2f %0.2f %0.2f\", c.get_inst_coverage(), "
      "h.p.get_inst_coverage(),\n"
      "             l.get_inst_coverage());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "25.00 50.00 75.00\n");
}

std::string Coverage(const std::string& src) {
  SimFixture f;
  const std::string kOut = RunCapture(src, f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
  return kOut;
}

TEST(CovergroupInstanceSim,
     DISABLED_AClockingEventOnARefFormalSamplesTheActual) {
  EXPECT_EQ(Coverage("module top;\n"
                     "  bit clk, a; int n, t;\n"
                     "  covergroup cg (ref bit c) @(posedge c);\n"
                     "    coverpoint a { bins one = {1}; bins zero = {0}; }\n"
                     "  endgroup\n"
                     "  cg g = new(clk);\n"
                     "  initial begin\n"
                     "    a = 1; #1 clk = 1; #1 clk = 0; a = 0;\n"
                     "    #1 clk = 1; #1;\n"
                     "    void'(g.get_inst_coverage(n, t));\n"
                     "    $display(\"n=%0d t=%0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "n=2 t=2\n");
}

TEST(CovergroupInstanceSim, AnUnstrobedEventSamplesEachOccurrenceInASlot) {
  EXPECT_EQ(Coverage("module top;\n"
                     "  bit clk; bit [1:0] v; int n, t;\n"
                     "  covergroup cg @(clk);\n"
                     "    coverpoint v { bins b[] = {[0:3]}; }\n"
                     "  endgroup\n"
                     "  cg c = new;\n"
                     "  initial begin\n"
                     "    v = 1; #1 clk = 1; #0 v = 2; clk = 0; #0 v = 3;\n"
                     "    clk = 1;\n"
                     "    #1 void'(c.get_inst_coverage(n, t));\n"
                     "    $display(\"n=%0d t=%0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "n=3 t=4\n");
}

TEST(CovergroupInstanceSim, AStrobedBlockEventSamplesAtOnce) {
  EXPECT_EQ(Coverage("module top;\n"
                     "  bit [1:0] v; int n, t;\n"
                     "  function void fn; endfunction\n"
                     "  covergroup cg @@(begin fn);\n"
                     "    type_option.strobe = 1;\n"
                     "    coverpoint v { bins one = {1}; bins three = {3}; }\n"
                     "  endgroup\n"
                     "  cg c = new;\n"
                     "  initial begin\n"
                     "    v = 1; fn(); v = 2;\n"
                     "    #1 void'(c.get_inst_coverage(n, t));\n"
                     "    $display(\"n=%0d t=%0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "n=1 t=2\n");
}

TEST(CovergroupInstanceSim, ABeginBlockEventSamplesAsAFunctionStarts) {
  EXPECT_EQ(Coverage("module top;\n"
                     "  bit [1:0] v; int n, t;\n"
                     "  function void fn; v = 3; endfunction\n"
                     "  covergroup cg @@(begin fn);\n"
                     "    coverpoint v { bins lo = {0}; bins three = {3}; }\n"
                     "  endgroup\n"
                     "  cg c = new;\n"
                     "  initial begin v = 0; fn(); "
                     "void'(c.get_inst_coverage(n, t)); "
                     "$display(\"n=%0d t=%0d\", n, t); end\n"
                     "endmodule\n"),
            "n=1 t=2\n");
}

TEST(CovergroupInstanceSim, DISABLED_ABlockEventSamplesAtAClassMethod) {
  EXPECT_EQ(Coverage("class C;\n"
                     "  function void m; top.v = 3; endfunction\n"
                     "endclass\n"
                     "module top;\n"
                     "  bit [1:0] v; int n, t;\n"
                     "  covergroup cg @@(begin C::m or end C::m);\n"
                     "    coverpoint v { bins zero = {0}; bins three = {3}; "
                     "bins two = {2}; }\n"
                     "  endgroup\n"
                     "  cg c = new;\n"
                     "  initial begin\n"
                     "    automatic C o = new;\n"
                     "    v = 0; o.m();\n"
                     "    void'(c.get_inst_coverage(n, t));\n"
                     "    $display(\"n=%0d t=%0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "n=2 t=3\n");
}

TEST(CovergroupInstanceSim,
     DISABLED_ABlockEventSamplesAtATaskOfAnotherInstance) {
  EXPECT_EQ(Coverage("module sub;\n"
                     "  task tk; top.v = 2; endtask\n"
                     "endmodule\n"
                     "module top;\n"
                     "  bit [1:0] v; int n, t;\n"
                     "  sub u();\n"
                     "  covergroup cg @@(begin u.tk);\n"
                     "    coverpoint v { bins one = {1}; bins two = {2}; }\n"
                     "  endgroup\n"
                     "  cg c = new;\n"
                     "  initial begin\n"
                     "    v = 1; u.tk();\n"
                     "    void'(c.get_inst_coverage(n, t));\n"
                     "    $display(\"n=%0d t=%0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "n=1 t=2\n");
}

TEST(CovergroupInstanceSim, AnEndBlockEventSamplesABlockNamedFromTheTop) {
  EXPECT_EQ(Coverage("module top;\n"
                     "  bit [1:0] v; int n, t;\n"
                     "  covergroup cg @@(end top.blk);\n"
                     "    coverpoint v { bins two = {2}; bins three = {3}; }\n"
                     "  endgroup\n"
                     "  cg c = new;\n"
                     "  initial begin\n"
                     "    v = 1;\n"
                     "    begin : blk v = 2; end\n"
                     "    v = 3;\n"
                     "    void'(c.get_inst_coverage(n, t));\n"
                     "    $display(\"n=%0d t=%0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "n=1 t=2\n");
}

TEST(CovergroupInstanceSim, AnInputFormalKeepsTheValuePassedAtNew) {
  EXPECT_EQ(Coverage("module top;\n"
                     "  int va, v; int n, t;\n"
                     "  covergroup cg (int lim);\n"
                     "    coverpoint v { bins b = {lim}; bins z = {1}; }\n"
                     "  endgroup\n"
                     "  cg c;\n"
                     "  initial begin\n"
                     "    va = 7; c = new(va); va = 1;\n"
                     "    v = 7; c.sample();\n"
                     "    void'(c.get_inst_coverage(n, t));\n"
                     "    $display(\"n=%0d t=%0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "n=1 t=2\n");
}

TEST(CovergroupTypeScopeSim,
     DISABLED_AGenerateBlockCovergroupHidesOneOfTheSameNameOutside) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  bit [2:0] v; int n, t;\n"
          "  covergroup cg; coverpoint v { bins b[] = {[0:1]}; }\n"
          "  endgroup\n"
          "  cg c = new;\n"
          "  if (1) begin : g1\n"
          "    covergroup cg; coverpoint v { bins b[] = {[0:6]}; }\n"
          "    endgroup\n"
          "    cg c = new;\n"
          "    if (1) begin : g2\n"
          "      covergroup cg; coverpoint v { bins b[] = {[0:3]}; "
          "}\n"
          "      endgroup\n"
          "      cg c = new;\n"
          "    end\n"
          "  end\n"
          "  for (genvar i = 0; i < 1; i++) begin : lp\n"
          "    covergroup cg; coverpoint v { bins b[] = {[0:2]}; }\n"
          "    endgroup\n"
          "    cg c = new;\n"
          "  end\n"
          "  initial begin\n"
          "    void'(c.get_inst_coverage(n, t)); $write(\"%0d \", t);\n"
          "    void'(g1.c.get_inst_coverage(n, t)); $write(\"%0d \", "
          "t);\n"
          "    void'(g1.g2.c.get_inst_coverage(n, t)); "
          "$write(\"%0d \", t);\n"
          "    void'(lp[0].c.get_inst_coverage(n, t)); $display(\"%0d\", t);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 7 4 3\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupNameScopeSim, AModulesCovergroupBuiltInABlockReadsTheModules) {
  EXPECT_EQ(CleanRun(std::string("module top;\n"
                                 "  bit [1:0] v;\n"
                                 "  covergroup cg;\n") +
                     kTwoBins +
                     "  if (1) begin : g\n"
                     "    bit [1:0] v;\n"
                     "    cg c = new;\n"
                     "    cg d;\n"
                     "    initial d = new;\n"
                     "  end\n"
                     "  initial begin\n"
                     "    #1 v = 1; g.v = 2; g.c.sample(); g.d.sample();\n"
                     "    g.v = 0; g.c.sample(); g.d.sample();\n"
                     "    $write(\"%0.2f %0.2f \", g.c.get_inst_coverage(),\n"
                     "           g.d.get_inst_coverage());\n"
                     "    v = 2; g.c.sample(); g.d.sample();\n"
                     "    $display(\"%0.2f %0.2f\", g.c.get_inst_coverage(),\n"
                     "             g.d.get_inst_coverage());\n"
                     "  end\n"
                     "endmodule\n"),
            "50.00 50.00 100.00 100.00\n");
}

TEST(CovergroupNameScopeSim, ABlocksCovergroupReadsTheBlocksNames) {
  EXPECT_EQ(CleanRun(std::string("module top;\n"
                                 "  bit [1:0] v;\n"
                                 "  if (1) begin : g\n"
                                 "    bit [1:0] v;\n"
                                 "  covergroup cg;\n") +
                     kTwoBins +
                     "    cg c = new;\n"
                     "    cg d;\n"
                     "    cg e;\n"
                     "    initial d = new;\n"
                     "    initial begin #2 v = 2; c.sample(); d.sample();\n"
                     "      e.sample(); end\n"
                     "  end\n"
                     "  initial begin\n"
                     "    g.e = new;\n"
                     "    #1 v = 2; g.v = 1;\n"
                     "    g.c.sample(); g.d.sample(); g.e.sample();\n"
                     "    $write(\"%0.2f %0.2f %0.2f \",\n"
                     "           g.c.get_inst_coverage(),\n"
                     "           g.d.get_inst_coverage(),\n"
                     "           g.e.get_inst_coverage());\n"
                     "    #2 $display(\"%0.2f %0.2f %0.2f\",\n"
                     "                g.c.get_inst_coverage(),\n"
                     "                g.d.get_inst_coverage(),\n"
                     "                g.e.get_inst_coverage());\n"
                     "  end\n"
                     "endmodule\n"),
            "50.00 50.00 50.00 100.00 100.00 100.00\n");
}

TEST(CovergroupNameScopeSim, ALoopBlocksCovergroupReadsItsOwnGenvar) {
  EXPECT_EQ(
      CleanRun(
          "module top;\n"
          "  bit [2:0] v;\n"
          "  for (genvar i = 1; i < 3; i++) begin : g\n"
          "    covergroup cg;\n"
          "      coverpoint v { bins a = {i}; bins b = {i + 2}; }\n"
          "    endgroup\n"
          "    cg c = new;\n"
          "    cg d;\n"
          "  end\n"
          "  initial begin\n"
          "    g[2].d = new;\n"
          "    v = 4; g[2].d.sample(); g[2].c.sample(); g[1].c.sample();\n"
          "    $write(\"%0.2f %0.2f %0.2f \", g[2].d.get_inst_coverage(),\n"
          "           g[2].c.get_inst_coverage(),\n"
          "           g[1].c.get_inst_coverage());\n"
          "    v = 2; g[2].d.sample(); g[2].c.sample();\n"
          "    $display(\"%0.2f %0.2f\", g[2].d.get_inst_coverage(),\n"
          "             g[2].c.get_inst_coverage());\n"
          "  end\n"
          "endmodule\n"),
      "50.00 50.00 0.00 100.00 100.00\n");
}

TEST(CovergroupNameScopeSim, BinsAndGuardsReadTheDeclaringScope) {
  EXPECT_EQ(
      CleanRun("module m;\n"
               "  localparam int N = 1;\n"
               "  bit on = 1; bit [1:0] v;\n"
               "  covergroup cg;\n"
               "    coverpoint v iff (on) { bins a = {N}; bins b = {N + 1}; }\n"
               "  endgroup\n"
               "  cg d;\n"
               "  if (1) begin : g\n"
               "    localparam int N = 2;\n"
               "    bit on = 0; bit [1:0] v;\n"
               "    cg e = new;\n"
               "    cg f;\n"
               "    initial f = new;\n"
               "  end\n"
               "endmodule\n"
               "module top;\n"
               "  localparam int N = 3;\n"
               "  bit on = 0; bit [1:0] v;\n"
               "  m u();\n"
               "  initial begin\n"
               "    u.d = new;\n"
               "    #1 u.v = 1;\n"
               "    u.d.sample(); u.g.e.sample(); u.g.f.sample();\n"
               "    $display(\"%0.2f %0.2f %0.2f\", u.d.get_inst_coverage(),\n"
               "             u.g.e.get_inst_coverage(),\n"
               "             u.g.f.get_inst_coverage());\n"
               "  end\n"
               "endmodule\n"),
      "50.00 50.00 50.00\n");
}

TEST(CovergroupNameScopeSim, ACrossReadsItsCoverpointsInTheDeclaringScope) {
  EXPECT_EQ(
      CleanRun(
          "module top;\n"
          "  bit [1:0] v, w;\n"
          "  function bit [1:0] f(); return w; endfunction\n"
          "  covergroup cg(int lo);\n"
          "    p: coverpoint v { bins a = {lo}; bins b = {lo + 1}; }\n"
          "    q: coverpoint f() { bins a = {lo}; bins b = {lo + 1}; }\n"
          "    x: cross p, q;\n"
          "  endgroup\n"
          "  if (1) begin : g\n"
          "    bit [1:0] v, w;\n"
          "    int one = 1;\n"
          "    function bit [1:0] f(); return 0; endfunction\n"
          "    cg d;\n"
          "    initial begin\n"
          "      d = new(one);\n"
          "      top.v = 1; top.w = 2; d.sample();\n"
          "      $display(\"%0.2f %0.2f %0.2f\", d.p.get_inst_coverage(),\n"
          "               d.q.get_inst_coverage(),\n"
          "               d.x.get_inst_coverage());\n"
          "    end\n"
          "  end\n"
          "endmodule\n"),
      "50.00 50.00 25.00\n");
}

TEST(CovergroupNameScopeSim, ABlockEventIsTheDeclaringInstances) {
  EXPECT_EQ(CleanRun(std::string("module m;\n"
                                 "  bit [1:0] v;\n"
                                 "  task t; endtask\n"
                                 "  covergroup cg @@(begin t);\n") +
                     kTwoBins +
                     "  cg d;\n"
                     "endmodule\n"
                     "module top;\n"
                     "  bit [1:0] v;\n"
                     "  m u();\n"
                     "  task t; endtask\n"
                     "  initial begin\n"
                     "    u.d = new;\n"
                     "    u.v = 1; u.t();\n"
                     "    $write(\"%0.2f \", u.d.get_inst_coverage());\n"
                     "    u.v = 2; t();\n"
                     "    $write(\"%0.2f \", u.d.get_inst_coverage());\n"
                     "    u.t();\n"
                     "    $display(\"%0.2f\", u.d.get_inst_coverage());\n"
                     "  end\n"
                     "endmodule\n"),
            "50.00 50.00 100.00\n");
}

TEST(CovergroupNameScopeSim, APackagesCovergroupReadsThePackagesNames) {
  EXPECT_EQ(
      CleanRun("package pk;\n"
               "  localparam int N = 1;\n"
               "  bit [1:0] v;\n"
               "  function bit on(); return 1; endfunction\n"
               "  covergroup cg;\n"
               "    coverpoint v iff (on()) "
               "{ bins a = {N}; bins b = {N + 1}; }\n"
               "  endgroup\n"
               "  class K;\n"
               "    covergroup kcg;\n"
               "      coverpoint v iff (on()) "
               "{ bins a = {N}; bins b = {N + 1}; }\n"
               "    endgroup\n"
               "    function new(); kcg = new; endfunction\n"
               "  endclass\n"
               "endpackage\n"
               "module top;\n"
               "  localparam int N = 2;\n"
               "  bit [1:0] v;\n"
               "  function bit on(); return 0; endfunction\n"
               "  pk::cg c = new;\n"
               "  pk::cg d;\n"
               "  pk::K k;\n"
               "  initial begin\n"
               "    d = new; k = new;\n"
               "    pk::v = 1; v = 2;\n"
               "    c.sample(); d.sample(); k.kcg.sample();\n"
               "    $display(\"%0.2f %0.2f %0.2f\", c.get_inst_coverage(),\n"
               "             d.get_inst_coverage(),\n"
               "             k.kcg.get_inst_coverage());\n"
               "  end\n"
               "endmodule\n"),
      "50.00 50.00 50.00\n");
}

TEST(CovergroupNameScopeSim, TheCompilationUnitsCovergroupReadsItsNames) {
  EXPECT_EQ(CleanRun("localparam int N = 1;\n"
                     "bit [1:0] v;\n"
                     "covergroup cg;\n"
                     "  coverpoint v { bins a = {N}; bins b = {N + 1}; }\n"
                     "endgroup\n"
                     "module top;\n"
                     "  localparam int N = 2;\n"
                     "  bit [1:0] v;\n"
                     "  cg c = new;\n"
                     "  cg d;\n"
                     "  initial begin\n"
                     "    d = new;\n"
                     "    $unit::v = 1; v = 2; c.sample(); d.sample();\n"
                     "    $display(\"%0.2f %0.2f\", c.get_inst_coverage(),\n"
                     "             d.get_inst_coverage());\n"
                     "  end\n"
                     "endmodule\n"),
            "50.00 50.00\n");
}

TEST(CovergroupInstanceSim, ALocalTakesTheInstanceALaterNewBuilds) {
  EXPECT_EQ(CleanRun(std::string("module top;\n  bit [1:0] v;\n"
                                 "  covergroup cg;\n") +
                     kTwoBins +
                     "  initial begin\n"
                     "    automatic cg l;\n"
                     "    l = new;\n"
                     "    v = 2; l.sample();\n"
                     "    $display(\"%0.2f\", l.get_inst_coverage());\n"
                     "  end\nendmodule\n"),
            "50.00\n");
}

}  // namespace
