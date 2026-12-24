#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>

#include "fixture_simulator.h"
#include "simulator/coverage.h"
#include "simulator/coverage_types.h"
#include "simulator/sim_context.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(Coverage, SetInstNameStoresName) {
  CoverageDB db;
  auto* g = db.CreateGroup("cg");
  CoverageDB::SetInstName(g, "u_dut");
  EXPECT_EQ(g->options.name, "u_dut");
}

TEST(Coverage, GetCoverageEmptyGroupReportsZeroBins) {
  CoverageDB db;
  auto* g = db.CreateGroup("cg");

  int32_t covered = -1;
  int32_t total = -1;
  EXPECT_DOUBLE_EQ(CoverageDB::GetCoverage(g, covered, total), 0.0);
  EXPECT_EQ(covered, 0);
  EXPECT_EQ(total, 0);
}

TEST(Coverage, SetInstNameOverwrites) {
  CoverageDB db;
  auto* g = db.CreateGroup("cg");
  CoverageDB::SetInstName(g, "first");
  CoverageDB::SetInstName(g, "second");
  EXPECT_EQ(g->options.name, "second");
}

TEST(CovergroupInstanceSim, SampleAndCoverageMethodsOnModuleInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v; int n, t;\n"
                       "  covergroup cg;\n"
                       "    coverpoint v { bins lo = {0}; bins hi = {3}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    v = 0; c.sample();\n"
                       "    v = 1; c.sample();\n"
                       "    $display(\"cov=%0.2f\", c.get_coverage());\n"
                       "    $display(\"inst=%0.2f\", c.get_inst_coverage());\n"
                       "    c.get_inst_coverage(n, t);\n"
                       "    $display(\"n=%0d t=%0d\", n, t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "cov=50.00\ninst=50.00\nn=1 t=2\n");
}

TEST(CovergroupInstanceSim, StopAndStartControlCollection) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] v;\n"
                 "  covergroup cg;\n"
                 "    coverpoint v { bins lo = {0}; bins hi = {3}; }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  initial begin\n"
                 "    c.stop(); v = 0; c.sample();\n"
                 "    $display(\"stopped=%0.2f\", c.get_inst_coverage());\n"
                 "    c.start(); v = 3; c.sample();\n"
                 "    $display(\"started=%0.2f\", c.get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "stopped=0.00\nstarted=50.00\n");
}

TEST(CovergroupInstanceSim, CoverageMethodThroughCoverpoint) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v; int n, t;\n"
                       "  covergroup cg;\n"
                       "    cp: coverpoint v { bins lo = {0}; bins hi = {3}; "
                       "bins mid = {1}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    v = 0; c.sample();\n"
                       "    void'(c.cp.get_inst_coverage(n, t));\n"
                       "    $display(\"n=%0d t=%0d\", n, t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=1 t=3\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, TypeCoverageThroughScopeOperator) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v;\n"
                       "  covergroup cg;\n"
                       "    coverpoint v { bins lo = {0}; bins hi = {3}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    v = 0; c.sample();\n"
                       "    $display(\"type=%0.2f\", cg::get_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "type=50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, SetInstNameSetsOptionName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit v;\n"
                       "  covergroup cg; coverpoint v; endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    c.set_inst_name(\"foo_inst\");\n"
                       "    $display(\"name=%s\", c.option.name);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "name=foo_inst\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, MethodsReachInstanceThroughHierarchicalName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module leaf;\n"
                 "  bit w;\n"
                 "  covergroup g; coverpoint w; endgroup\n"
                 "  g k = new;\n"
                 "endmodule\n"
                 "module top;\n"
                 "  leaf u1(); leaf u2();\n"
                 "  initial begin\n"
                 "    u1.k.sample();\n"
                 "    $display(\"%0.2f/%0.2f\", u1.k.get_inst_coverage(), "
                 "u2.k.get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "50.00/0.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, HierarchicalSampleReadsTheInstanceScope) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("interface ifc;\n"
                 "  bit [1:0] v;\n"
                 "  covergroup cg;\n"
                 "    coverpoint v { bins a = {0}; bins b = {1}; bins c = {2}; "
                 "bins d = {3}; }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "endinterface\n"
                 "module leaf;\n"
                 "  bit [1:0] v;\n"
                 "  covergroup cg;\n"
                 "    coverpoint v { bins a = {0}; bins b = {1}; bins c = {2}; "
                 "bins d = {3}; }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "endmodule\n"
                 "module top;\n"
                 "  bit [1:0] v = 3;\n"
                 "  leaf u1();\n"
                 "  ifc i();\n"
                 "  initial begin\n"
                 "    u1.v = 1; u1.c.sample(); u1.v = 2; u1.c.sample();\n"
                 "    i.v = 1; i.c.sample(); i.v = 2; i.c.sample();\n"
                 "    $display(\"%0.2f %0.2f\", u1.c.get_inst_coverage(),\n"
                 "             i.c.get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "50.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, GenerateBlockInstanceReachedByHierarchicalName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  bit [1:0] v;\n"
          "  covergroup cg;\n"
          "    coverpoint v { bins a = {0}; bins b = {1}; bins c = {2}; "
          "bins d = {3}; }\n"
          "  endgroup\n"
          "  for (genvar g = 0; g < 2; g++) begin : G\n"
          "    cg c = new;\n"
          "  end\n"
          "  if (1) begin : B\n"
          "    cg c = new;\n"
          "  end\n"
          "  initial begin\n"
          "    v = 1; G[1].c.sample(); B.c.sample(); v = 2; B.c.sample();\n"
          "    $display(\"%0.2f %0.2f %0.2f\", G[0].c.get_inst_coverage(),\n"
          "             G[1].c.get_inst_coverage(), "
          "B.c.get_inst_coverage());\n"
          "  end\n"
          "endmodule\n",
          f),
      "0.00 25.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, TopRootedNameReachesInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module leaf;\n"
                "  initial #1 top.c.sample();\n"
                "endmodule\n"
                "module top;\n"
                "  bit [1:0] v = 1;\n"
                "  covergroup cg; coverpoint v { bins a = {1}; bins b = {2}; } "
                "endgroup\n"
                "  cg c = new;\n"
                "  leaf u();\n"
                "  initial begin\n"
                "    #2 v = 2; top.c.sample();\n"
                "    $display(\"%0.2f\", c.get_inst_coverage());\n"
                "  end\n"
                "endmodule\n",
                f),
            "100.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, VirtualInterfaceReachesInstance) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface ifc;\n"
          "  bit [1:0] v;\n"
          "  covergroup cg; coverpoint v { bins a = {1}; bins b = {2}; } "
          "endgroup\n"
          "  cg c = new;\n"
          "endinterface\n"
          "class M;\n"
          "  virtual ifc vif;\n"
          "  function void hit(); vif.c.sample(); endfunction\n"
          "  function real r(); return vif.c.get_inst_coverage(); "
          "endfunction\n"
          "endclass\n"
          "module top;\n"
          "  ifc i();\n"
          "  M m;\n"
          "  virtual ifc w;\n"
          "  initial begin\n"
          "    m = new; m.vif = i; w = i;\n"
          "    i.v = 2; m.hit();\n"
          "    $display(\"%0.2f %0.2f\", m.r(), w.c.get_inst_coverage());\n"
          "  end\n"
          "endmodule\n",
          f),
      "50.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, MethodOnReturnedHandleReachesTheInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module top;\n"
                "  bit [1:0] v;\n"
                "  covergroup cg; coverpoint v { bins a = {1}; bins b = {2}; } "
                "endgroup\n"
                "  cg c = new;\n"
                "  function cg pick(); return c; endfunction\n"
                "  initial begin\n"
                "    v = 1; pick().sample();\n"
                "    $display(\"%0.2f %0.2f\", c.get_inst_coverage(),\n"
                "             pick().get_inst_coverage());\n"
                "  end\n"
                "endmodule\n",
                f),
            "50.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, SampleStatementOnReturnedHandleCallsItOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v;\n"
                       "  int calls;\n"
                       "  covergroup cg; coverpoint v { bins a = {1}; bins b = "
                       "{2}; } endgroup\n"
                       "  cg c = new;\n"
                       "  function cg pick(); calls++; return c; endfunction\n"
                       "  initial begin\n"
                       "    v = 1; pick().sample();\n"
                       "    $display(\"%0d %0.2f\", calls, "
                       "c.get_inst_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, ACoverpointsTypeCoverageCountsItsBinsInEveryInstance) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int a, b, c, d, cov, tot;\n"
      "  string s;\n"
      "  covergroup cg (int xb, yb, ref int x, y);\n"
      "    coverpoint x {bins xbins[] = {[0:xb]};}\n"
      "    coverpoint y {bins ybins[] = {[0:yb]};}\n"
      "  endgroup\n"
      "  cg cv1 = new(1, 2, a, b);\n"
      "  cg cv2 = new(3, 6, c, d);\n"
      "  initial begin\n"
      "    a = 0; b = 0; c = 9; d = 9;\n"
      "    cv1.sample();\n"
      "    void'(cv1.x.get_inst_coverage(cov, tot)); s = "
      "$sformatf(\"%0d/%0d\", cov, tot);\n"
      "    void'(cv1.get_inst_coverage(cov, tot)); s = {s, $sformatf(\" "
      "%0d/%0d\", cov, tot)};\n"
      "    void'(cg::x::get_coverage(cov, tot)); s = {s, $sformatf(\" "
      "%0d/%0d\", cov, tot)};\n"
      "    void'(cg::get_coverage(cov, tot)); s = {s, $sformatf(\" %0d/%0d\", "
      "cov, tot)};\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1/2 2/5 1/6 2/16\n");
}

TEST(CoverageMethodSim, StopOnACoverpointOrCrossStopsItsCollection) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  covergroup cg with function sample(int x, bit a, bit b);\n"
      "    cp: coverpoint x {bins b[] = {[0:3]};}\n"
      "    ca: coverpoint a;\n"
      "    cb: coverpoint b;\n"
      "    cr: cross ca, cb;\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    c.sample(0, 0, 0);\n"
      "    c.cp.stop();\n"
      "    c.cr.stop();\n"
      "    c.sample(1, 1, 1);\n"
      "    $write(\"%0.2f \", c.cp.get_inst_coverage());\n"
      "    c.cp.start();\n"
      "    c.sample(2, 1, 1);\n"
      "    $display(\"%0.2f %0.2f\", c.cp.get_inst_coverage(), "
      "c.cr.get_inst_coverage());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "25.00 50.00 25.00\n");
}

TEST(CoverageMethodSim, ARealCoverpointStopsAndCrossesReportTheirTypeCoverage) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  covergroup cg with function sample(real r, bit a, bit b);\n"
      "    cr: coverpoint r { bins lo = {[0.0:1.0]}; bins hi = {[2.0:3.0]}; }\n"
      "    ca: coverpoint a;\n"
      "    cb: coverpoint b;\n"
      "    ab: cross ca, cb;\n"
      "  endgroup\n"
      "  cg c1 = new, c2 = new;\n"
      "  int cov, tot;\n"
      "  initial begin\n"
      "    c1.sample(0.5, 0, 0);\n"
      "    c1.cr.stop();\n"
      "    c1.sample(2.5, 1, 1);\n"
      "    $write(\"%0.2f \", c1.cr.get_inst_coverage());\n"
      "    c2.sample(2.5, 0, 1);\n"
      "    $write(\"%0.2f %0.2f \", c1.ca.get_coverage(), "
      "c1.ab.get_coverage());\n"
      "    void'(cg::ab::get_coverage(cov, tot));\n"
      "    $display(\"%0d/%0d\", cov, tot);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "50.00 75.00 37.50 3/8\n");
}

TEST(CoverageMethodSim, TypeCoverageThroughTypeOrInstanceIsTheAverage) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  covergroup cg with function sample(bit [1:0] x, bit y);\n"
      "    cx: coverpoint x { bins b[] = {[0:3]}; }\n"
      "    cy: coverpoint y;\n"
      "    xy: cross cx, cy;\n"
      "  endgroup\n"
      "  cg c1 = new, c2 = new;\n"
      "  initial begin\n"
      "    c1.sample(0, 0);\n"
      "    c2.sample(1, 1); c2.sample(2, 1);\n"
      "    $display(\"%0.2f %0.2f %0.2f %0.2f %0.2f\", "
      "c1.get_inst_coverage(),\n"
      "             c2.get_inst_coverage(), cg::get_coverage(),\n"
      "             c1.get_coverage(), c2.get_coverage());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "29.17 41.67 35.42 35.42 35.42\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, InstanceCoverageTellsTwoLiveInstancesApart) {
  SimFixture f;
  auto out = RunCapture(
      "module top;\n"
      "  bit [1:0] v;\n"
      "  covergroup cg;\n"
      "    coverpoint v { bins b[] = {[0:3]}; }\n"
      "  endgroup\n"
      "  cg c1 = new;\n"
      "  cg c2 = new;\n"
      "  initial begin\n"
      "    v = 0; c1.sample();\n"
      "    v = 1; c2.sample(); v = 2; c2.sample(); v = 3; c2.sample();\n"
      "    $display(\"%0.2f %0.2f %0.2f %0.2f\", c1.get_inst_coverage(),\n"
      "             c2.get_inst_coverage(), cg::get_coverage(),\n"
      "             c1.get_coverage());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "25.00 75.00 50.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, AnItemsInstanceValueIsItsCoveredOverItsBins) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int n, m;\n"
      "  real r;\n"
      "  covergroup cg with function sample(bit [1:0] x, bit [1:0] y);\n"
      "    cx: coverpoint x { bins b[] = {[0:2]}; }\n"
      "    cy: coverpoint y { bins b[] = {[0:3]}; }\n"
      "    xy: cross cx, cy;\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    c.sample(1, 2);\n"
      "    r = c.cx.get_inst_coverage(n, m);\n"
      "    $write(\"%0.2f %0d/%0d \", r, n, m);\n"
      "    r = c.xy.get_inst_coverage(n, m);\n"
      "    $display(\"%0.2f %0d/%0d\", r, n, m);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "33.33 1/3 8.33 1/12\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, TypeCountsThroughAnInstanceSpanEveryInstance) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int a, b, c, d, n, m;\n"
      "  covergroup cg (int xb, yb, ref int x, y);\n"
      "    coverpoint x {bins xbins[] = {[0:xb]};}\n"
      "    coverpoint y {bins ybins[] = {[0:yb]};}\n"
      "  endgroup\n"
      "  cg cv1 = new(1, 2, a, b);\n"
      "  cg cv2 = new(3, 6, c, d);\n"
      "  initial begin\n"
      "    a = 0; b = 0; c = 2; d = 9;\n"
      "    cv1.sample(); cv2.sample();\n"
      "    c = 3; cv2.sample();\n"
      "    void'(cv1.x.get_coverage(n, m));\n"
      "    $write(\"%0d/%0d \", n, m);\n"
      "    void'(cv1.get_coverage(n, m));\n"
      "    $display(\"%0d/%0d\", n, m);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "3/6 4/16\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, StartResumesARealCoverpointAndACross) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  covergroup cg with function sample(real r, bit a, bit b);\n"
      "    cr: coverpoint r { bins lo = {[0.0:1.0]}; bins hi = {[2.0:3.0]}; }\n"
      "    ca: coverpoint a;\n"
      "    cb: coverpoint b;\n"
      "    ab: cross ca, cb;\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    c.sample(0.5, 0, 0);\n"
      "    c.cr.stop();\n"
      "    c.ab.stop();\n"
      "    c.sample(2.5, 1, 1);\n"
      "    $write(\"%0.2f %0.2f \", c.cr.get_inst_coverage(),\n"
      "           c.ab.get_inst_coverage());\n"
      "    c.cr.start();\n"
      "    c.ab.start();\n"
      "    c.sample(2.5, 1, 1);\n"
      "    $display(\"%0.2f %0.2f\", c.cr.get_inst_coverage(),\n"
      "             c.ab.get_inst_coverage());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "50.00 25.00 100.00 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, MethodsCalledFromAFinalBlock) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int p;\n"
      "  covergroup cg with function sample(int x);\n"
      "    coverpoint x { bins lo = {1}; bins hi = {3}; }\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  final begin\n"
      "    c.sample(3);\n"
      "    p = c.get_inst_coverage();\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
  f.ctx.RunFinalBlocks();
  EXPECT_EQ(var->value.ToUint64(), 50u);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, ACoverageQueryIsAReal) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  bit v;\n"
      "  covergroup cg;\n"
      "    cp: coverpoint v;\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial $display(\"%0d %0d %0d\", $bits(c.get_coverage()),\n"
      "                   $bits(c.get_inst_coverage()),\n"
      "                   $bits(c.cp.get_inst_coverage()));\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "64 64 64\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, ATypesCountsTakeItsCrossesInEveryInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit x, y; int n, m;\n"
                       "  covergroup cg;\n"
                       "    px: coverpoint x;\n"
                       "    py: coverpoint y;\n"
                       "    xy: cross px, py;\n"
                       "  endgroup\n"
                       "  cg c1 = new, c2 = new;\n"
                       "  initial begin\n"
                       "    x = 0; y = 0; c1.sample();\n"
                       "    x = 1; y = 1; c2.sample();\n"
                       "    void'(cg::get_coverage(n, m));\n"
                       "    $display(\"%0d/%0d\", n, m);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "6/16\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, TheCountsGoToElementsMembersAndProperties) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  bit x, y;\n"
                 "  int a[2]; int d[]; int aa[string];\n"
                 "  typedef struct { int n; int m; } pair_t;\n"
                 "  pair_t s;\n"
                 "  class K; int n; int m; endclass\n"
                 "  K k = new;\n"
                 "  covergroup cg;\n"
                 "    px: coverpoint x;\n"
                 "    py: coverpoint y;\n"
                 "    xy: cross px, py;\n"
                 "  endgroup\n"
                 "  cg c1 = new, c2 = new;\n"
                 "  initial begin\n"
                 "    d = new[2];\n"
                 "    c1.sample(); x = 1; c2.sample();\n"
                 "    void'(c1.get_inst_coverage(a[0], a[1]));\n"
                 "    void'(c1.px.get_inst_coverage(d[0], d[1]));\n"
                 "    void'(c1.xy.get_inst_coverage(aa[\"n\"], aa[\"m\"]));\n"
                 "    void'(c1.get_coverage(s.n, s.m));\n"
                 "    void'(cg::px::get_coverage(k.n, k.m));\n"
                 "    $display(\"%0d/%0d %0d/%0d %0d/%0d\", a[0], a[1],\n"
                 "             d[0], d[1], aa[\"n\"], aa[\"m\"]);\n"
                 "    $display(\"%0d/%0d %0d/%0d\", s.n, s.m, k.n, k.m);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3/8 1/2 1/4\n6/16 2/4\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

struct CountsPlace {
  const char* declared;
  const char* made;
  const char* covered;
  const char* total;
};

TEST(CoverageMethodSim, EachQueryOfAGroupAndItsItemsGivesItsCountsToAnyPlace) {
  for (const CountsPlace& place :
       {CountsPlace{.declared = "int a[2];",
                    .made = "",
                    .covered = "a[0]",
                    .total = "a[1]"},
        CountsPlace{.declared = "int d[];",
                    .made = "d = new[2];",
                    .covered = "d[0]",
                    .total = "d[1]"},
        CountsPlace{.declared = "int aa[string];",
                    .made = "",
                    .covered = "aa[\"n\"]",
                    .total = "aa[\"m\"]"},
        CountsPlace{.declared = "struct { int n; int m; } s;",
                    .made = "",
                    .covered = "s.n",
                    .total = "s.m"},
        CountsPlace{.declared = "class K; int n; int m; endclass K k = new;",
                    .made = "",
                    .covered = "k.n",
                    .total = "k.m"}}) {
    SCOPED_TRACE(place.declared);
    SimFixture f;
    EXPECT_EQ(
        RunCapture(
            std::format("module t;\n"
                        "  bit x, y;\n"
                        "  {0}\n"
                        "  covergroup cg;\n"
                        "    px: coverpoint x;\n"
                        "    py: coverpoint y;\n"
                        "    xy: cross px, py;\n"
                        "  endgroup\n"
                        "  cg c1 = new, c2 = new;\n"
                        "  initial begin\n"
                        "    {1}\n"
                        "    c1.sample(); x = 1; c2.sample();\n"
                        "    void'(c1.get_inst_coverage({2}, {3}));\n"
                        "    $display(\"%0d/%0d\", {2}, {3});\n"
                        "    void'(c1.px.get_inst_coverage({2}, {3}));\n"
                        "    $display(\"%0d/%0d\", {2}, {3});\n"
                        "    void'(c1.px.get_coverage({2}, {3}));\n"
                        "    $display(\"%0d/%0d\", {2}, {3});\n"
                        "    void'(c1.get_coverage({2}, {3}));\n"
                        "    $display(\"%0d/%0d\", {2}, {3});\n"
                        "    void'(c1.xy.get_inst_coverage({2}, {3}));\n"
                        "    $display(\"%0d/%0d\", {2}, {3});\n"
                        "    void'(c1.xy.get_coverage({2}, {3}));\n"
                        "    $display(\"%0d/%0d\", {2}, {3});\n"
                        "  end\n"
                        "endmodule\n",
                        place.declared, place.made, place.covered, place.total),
            f),
        "3/8\n1/2\n2/4\n6/16\n1/4\n2/8\n");
    EXPECT_EQ(f.diag.ErrorCount(), 0u);
  }
}

TEST(CoverageMethodSim, AMethodsQueriesOfItsGroupsItemsCountIntoItsObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class K;\n"
                       "  bit x, y; int n; int m;\n"
                       "  covergroup cg;\n"
                       "    px: coverpoint x;\n"
                       "    py: coverpoint y;\n"
                       "    xy: cross px, py;\n"
                       "  endgroup\n"
                       "  function new(); cg = new; endfunction\n"
                       "  function void read();\n"
                       "    void'(cg.get_inst_coverage(n, m));\n"
                       "    $display(\"%0d/%0d\", n, m);\n"
                       "    void'(cg.px.get_inst_coverage(n, m));\n"
                       "    $display(\"%0d/%0d\", n, m);\n"
                       "    void'(cg.px.get_coverage(n, m));\n"
                       "    $display(\"%0d/%0d\", n, m);\n"
                       "    void'(cg.get_coverage(n, m));\n"
                       "    $display(\"%0d/%0d\", n, m);\n"
                       "    void'(cg.xy.get_inst_coverage(n, m));\n"
                       "    $display(\"%0d/%0d\", n, m);\n"
                       "    void'(cg.xy.get_coverage(n, m));\n"
                       "    $display(\"%0d/%0d\", n, m);\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  K k1 = new, k2 = new;\n"
                       "  initial begin\n"
                       "    k2.x = 1;\n"
                       "    k1.cg.sample(); k2.cg.sample();\n"
                       "    k1.read();\n"
                       "    $display(\"%0d %0d/%0d\", k1.n, k2.n, k2.m);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3/8\n1/2\n2/4\n6/16\n1/4\n2/8\n2 0/0\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, AMethodGivesTheCountsToItsOwnObjectsProperties) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class K;\n"
                 "  bit x; int n; int m; static int p; static int q;\n"
                 "  covergroup cg; cp: coverpoint x; endgroup\n"
                 "  function new(); cg = new; endfunction\n"
                 "  function void read();\n"
                 "    cg.sample();\n"
                 "    void'(cg.get_inst_coverage(n, m));\n"
                 "    void'(cg.get_coverage(p, q));\n"
                 "  endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  K k = new;\n"
                 "  initial begin\n"
                 "    k.read();\n"
                 "    $display(\"%0d/%0d %0d/%0d\", k.n, k.m, K::p, K::q);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1/2 1/2\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, ACountGivenToAVariableWakesTheProcessWaitingOnIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit x; int n, m;\n"
                       "  covergroup cg; coverpoint x; endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    @(m) $display(\"%0d/%0d at %0d\", n, m, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    c.sample();\n"
                       "    #1 void'(c.get_inst_coverage(n, m));\n"
                       "    #1 m = 9;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1/2 at 1\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CoverageMethodSim, AClassMayNameItsOwnStaticMethodsAsACovergroupDoes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class D;\n"
                       "  static function real get_coverage();\n"
                       "    return 12.5;\n"
                       "  endfunction\n"
                       "  static function int start(); return 4; endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  bit v;\n"
                       "  covergroup cg; coverpoint v; endgroup\n"
                       "  cg c;\n"
                       "  initial begin\n"
                       "    $display(\"%0.2f %0d\", D::get_coverage(),\n"
                       "             D::start());\n"
                       "    c = new;\n"
                       "    c.sample();\n"
                       "    $display(\"%0.2f %0d %0.2f\", D::get_coverage(),\n"
                       "             D::start(), cg::get_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "12.50 4\n12.50 4 50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, AStopKeepsTheCoverageCollectedBeforeIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v;\n"
                       "  covergroup cg;\n"
                       "    coverpoint v { bins lo = {0}; bins hi = {3}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    v = 0; c.sample(); c.stop();\n"
                       "    v = 3; c.sample();\n"
                       "    $display(\"%0.2f\", c.get_inst_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

}  // namespace
