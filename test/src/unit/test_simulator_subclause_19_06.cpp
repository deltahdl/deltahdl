#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_coverage.h"
#include "simulator/coverage.h"
#include "simulator/coverage_types.h"

using namespace delta;

namespace {

TEST(Coverage, CrossCoverageCreation) {
  CoverageDB db;
  auto* g = SetupTwoPointCross(db);
  EXPECT_EQ(g->crosses.size(), 1u);
  EXPECT_EQ(g->crosses[0].bins.size(), 2u);
}

TEST(Coverage, CrossCoverageSampling) {
  CoverageDB db;
  auto* g = SetupTwoPointCross(db);

  db.Sample(g, {{"a", 0}, {"b", 0}});
  EXPECT_EQ(g->crosses[0].bins[0].hit_count, 1u);
  EXPECT_EQ(g->crosses[0].bins[1].hit_count, 0u);

  db.Sample(g, {{"a", 1}, {"b", 1}});
  EXPECT_EQ(g->crosses[0].bins[1].hit_count, 1u);
}

TEST(Coverage, CrossIffGuards) {
  CoverageDB db;
  auto* g = SetupTwoPointCross(db);
  auto& cross = g->crosses[0];

  cross.has_iff_guard = true;
  cross.iff_guard_value = false;
  db.Sample(g, {{"a", 0}, {"b", 0}});
  EXPECT_EQ(cross.bins[0].hit_count, 0u);

  cross.iff_guard_value = true;
  cross.bins[0].has_iff_guard = true;
  cross.bins[0].iff_guard_value = false;
  db.Sample(g, {{"a", 0}, {"b", 0}});
  EXPECT_EQ(cross.bins[0].hit_count, 0u);

  cross.bins[0].iff_guard_value = true;
  db.Sample(g, {{"a", 0}, {"b", 0}});
  EXPECT_EQ(cross.bins[0].hit_count, 1u);
}

TEST(CovergroupInstanceSim, CrossedVariableGetsImplicitCoverpoint) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] x; bit y; int n, t;\n"
                       "  covergroup cg;\n"
                       "    cx: coverpoint x { bins a = {0}; bins b = {1}; }\n"
                       "    xy: cross cx, y;\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    x = 0; y = 1; c.sample();\n"
                       "    void'(c.get_inst_coverage(n, t));\n"
                       "    $display(\"n=%0d t=%0d\", n, t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=3 t=8\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

std::string CrossRun(const std::string& design) {
  SimFixture f;
  std::string out = RunCapture(design, f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
  return out;
}

TEST(CovergroupInstanceSim, ACrossFromSourceHasTheProductOfItsItemsBins) {
  EXPECT_EQ(CrossRun("module top;\n"
                     "  bit [1:0] a, b; bit c; int n, t;\n"
                     "  covergroup cg;\n"
                     "    ca: coverpoint a { bins a0 = {0}; bins a1 = {1}; }\n"
                     "    cb: coverpoint b { bins b0 = {0}; bins b1 = {1};\n"
                     "      bins b2 = {2}; }\n"
                     "    x3: cross ca, cb, c;\n"
                     "  endgroup\n"
                     "  cg g = new;\n"
                     "  initial begin\n"
                     "    a = 1; b = 2; c = 1; g.sample();\n"
                     "    a = 1; b = 2; c = 0; g.sample();\n"
                     "    a = 3; b = 2; c = 0; g.sample();\n"
                     "    void'(g.x3.get_inst_coverage(n, t));\n"
                     "    $display(\"%0d %0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "2 12\n");
}

TEST(CovergroupInstanceSim, ACrossIffGuardFalseLeavesEveryCrossBinAlone) {
  EXPECT_EQ(CrossRun("module top;\n"
                     "  bit [1:0] a; bit b, en; int n, t;\n"
                     "  covergroup cg;\n"
                     "    ca: coverpoint a { bins a0 = {0}; bins a1 = {1}; }\n"
                     "    xi: cross ca, b iff (en);\n"
                     "  endgroup\n"
                     "  cg g = new;\n"
                     "  initial begin\n"
                     "    en = 0; a = 0; b = 1; g.sample();\n"
                     "    void'(g.xi.get_inst_coverage(n, t));\n"
                     "    $display(\"%0d %0d\", n, t);\n"
                     "    en = 1; a = 1; b = 0; g.sample();\n"
                     "    void'(g.xi.get_inst_coverage(n, t));\n"
                     "    $display(\"%0d %0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "0 4\n1 4\n");
}

TEST(CovergroupInstanceSim, ACoverpointOverAnExpressionCanBeCrossed) {
  EXPECT_EQ(CrossRun("module top;\n"
                     "  bit [1:0] a; bit [3:0] b, c; int n, t;\n"
                     "  covergroup cg;\n"
                     "    BC: coverpoint b + c;\n"
                     "    xe: cross a, BC;\n"
                     "  endgroup\n"
                     "  cg g = new;\n"
                     "  initial begin\n"
                     "    a = 2; b = 9; c = 9; g.sample();\n"
                     "    void'(g.xe.get_inst_coverage(n, t));\n"
                     "    $display(\"%0d %0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "1 64\n");
}

TEST(CovergroupInstanceSim, DefaultIgnoredAndIllegalBinsFromSourceFormNoCross) {
  EXPECT_EQ(CrossRun("module top;\n"
                     "  bit [1:0] a; bit [3:0] b; int n, t;\n"
                     "  covergroup cg;\n"
                     "    ca: coverpoint a { bins a0 = {0}; bins a1 = {1};\n"
                     "      bins a2 = {2}; }\n"
                     "    cd: coverpoint b { bins d0 = {0}; bins d1 = {1};\n"
                     "      bins dd = default; ignore_bins ig = {2};\n"
                     "      illegal_bins il = {3}; }\n"
                     "    xd: cross ca, cd;\n"
                     "  endgroup\n"
                     "  cg g = new;\n"
                     "  initial begin\n"
                     "    a = 0; b = 0; g.sample();\n"
                     "    a = 1; b = 5; g.sample();\n"
                     "    a = 2; b = 2; g.sample();\n"
                     "    void'(g.xd.get_inst_coverage(n, t));\n"
                     "    $display(\"%0d %0d\", n, t);\n"
                     "  end\n"
                     "endmodule\n"),
            "1 6\n");
}

TEST(CovergroupInstanceSim, ImportedFormalAndPropertyCrossItemsGetCoverpoints) {
  EXPECT_EQ(
      CrossRun("package p; bit pv; endpackage\n"
               "module top;\n"
               "  import p::*;\n"
               "  bit [1:0] a; bit ff; int n, t;\n"
               "  class K;\n"
               "    bit kp; bit [1:0] kq;\n"
               "    covergroup kg;\n"
               "      cq: coverpoint kq { bins q0 = {0}; bins q1 = {1}; }\n"
               "      kx: cross cq, kp;\n"
               "    endgroup\n"
               "    function new(); kg = new; endfunction\n"
               "  endclass\n"
               "  covergroup cg (ref bit f);\n"
               "    ca: coverpoint a { bins a0 = {0}; bins a1 = {1};\n"
               "      bins a2 = {2}; }\n"
               "    xp: cross ca, pv;\n"
               "    xf: cross ca, f;\n"
               "  endgroup\n"
               "  cg g = new(ff);\n"
               "  K k = new;\n"
               "  initial begin\n"
               "    a = 1; pv = 0; ff = 1; g.sample();\n"
               "    a = 1; pv = 1; ff = 1; g.sample();\n"
               "    k.kq = 1; k.kp = 1; k.kg.sample();\n"
               "    void'(g.xp.get_inst_coverage(n, t));\n"
               "    $display(\"%0d %0d\", n, t);\n"
               "    void'(g.xf.get_inst_coverage(n, t));\n"
               "    $display(\"%0d %0d\", n, t);\n"
               "    void'(k.kg.kx.get_inst_coverage(n, t));\n"
               "    $display(\"%0d %0d\", n, t);\n"
               "  end\n"
               "endmodule\n"),
      "2 6\n1 6\n1 4\n");
}

TEST(CovergroupInstanceSim,
     ACrossOfACoverpointWithOnlyADefaultBinHasNoProduct) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] a, b; int n, t; real r;\n"
                 "  covergroup cg;\n"
                 "    ca: coverpoint a { bins d = default; }\n"
                 "    cb: coverpoint b { bins b0 = {0}; bins b1 = {1}; }\n"
                 "    X: cross ca, cb;\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  initial begin\n"
                 "    a = 0; b = 0; c.sample();\n"
                 "    r = c.X.get_inst_coverage(n, t);\n"
                 "    $display(\"%0.2f %0d %0d\", r, n, t);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0.00 0 0\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

}  // namespace
