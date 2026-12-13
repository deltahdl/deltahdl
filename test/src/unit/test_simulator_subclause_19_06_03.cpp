#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(CovergroupInstanceSim, IllegalCrossProductIsRunTimeError) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] x, y;\n"
                       "  covergroup zz (int bad);\n"
                       "    coverpoint x; coverpoint y; cross x, y;\n"
                       "    xy: cross x, y { illegal_bins illegal = binsof(y) "
                       "intersect {bad}; }\n"
                       "  endgroup\n"
                       "  zz c = new(3);\n"
                       "  initial begin\n"
                       "    x = 0; y = 1; c.sample();\n"
                       "    y = 3; c.sample();\n"
                       "    $display(\"done\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "done\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "sampled values of cross 'xy' fall in its illegal "
                            "bins 'illegal'",
                            10, "19.6.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(CovergroupInstanceSim, IllegalSelectionJoinedByAndIsRunTimeError) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  bit [1:0] x, y;\n"
          "  covergroup cg;\n"
          "    coverpoint x; coverpoint y;\n"
          "    xy: cross x, y { illegal_bins bad = binsof(x) intersect {0} && "
          "binsof(y) intersect {1}; }\n"
          "  endgroup\n"
          "  cg c = new;\n"
          "  initial begin x = 0; y = 1; c.sample(); $display(\"done\"); end\n"
          "endmodule\n",
          f),
      "done\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "sampled values of cross 'xy' fall in its illegal bins 'bad'", 8,
      "19.6.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(CovergroupInstanceSim, IllegalProductsLeaveTheCoverageCountFromSource) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] a, b; int n, t;\n"
                 "  covergroup cg;\n"
                 "    ca: coverpoint a { bins a0 = {0}; bins a1 = {1}; }\n"
                 "    cb: coverpoint b { bins b0 = {0}; bins b1 = {1}; }\n"
                 "    X: cross ca, cb { illegal_bins il = binsof(cb.b1); "
                 "}\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  initial begin\n"
                 "    a = 1; b = 0; c.sample();\n"
                 "    void'(c.X.get_inst_coverage(n, t));\n"
                 "    $display(\"%0d %0d\", n, t);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 2\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, AnIllegalProductIgnoredOrInABinIsStillAnError) {
  SimFixture f;
  RunCapture(
      "module top;\n"
      "  bit [1:0] a, b;\n"
      "  covergroup cg;\n"
      "    ca: coverpoint a { bins a0 = {0}; bins a1 = {1}; }\n"
      "    cb: coverpoint b { bins b0 = {0}; bins b1 = {1}; }\n"
      "    X: cross ca, cb {\n"
      "      bins sel = binsof(ca.a1);\n"
      "      ignore_bins ig = binsof(cb.b1);\n"
      "      illegal_bins il = binsof(ca.a1) && binsof(cb.b1);\n"
      "    }\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    a = 1; b = 0; c.sample();\n"
      "    a = 1; b = 1; c.sample();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "sampled values of cross 'X' fall in its illegal "
                            "bins 'il'",
                            15, "19.6.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(CovergroupInstanceSim, AnIllegalProductOnlyIgnoredOrOnlyInABinIsAnError) {
  SimFixture f;
  RunCapture(
      "module top;\n"
      "  bit [1:0] a, b;\n"
      "  covergroup cg;\n"
      "    ca: coverpoint a { bins a0 = {0}; bins a1 = {1}; }\n"
      "    cb: coverpoint b { bins b0 = {0}; bins b1 = {1}; }\n"
      "    I: cross ca, cb {\n"
      "      ignore_bins ig = binsof(ca.a1) && binsof(cb.b1);\n"
      "      illegal_bins il = binsof(ca.a1) && binsof(cb.b1);\n"
      "    }\n"
      "    B: cross ca, cb {\n"
      "      bins sel = binsof(ca.a1);\n"
      "      illegal_bins il = binsof(ca.a1) && binsof(cb.b1);\n"
      "    }\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    a = 1; b = 0; c.sample();\n"
      "    a = 1; b = 1; c.sample();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "sampled values of cross 'I' fall in its illegal "
                            "bins 'il'",
                            18, "19.6.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "sampled values of cross 'B' fall in its illegal "
                            "bins 'il'",
                            18, "19.6.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(CovergroupInstanceSim, AnIgnoredProductBesideIllegalBinsIsNoError) {
  SimFixture f;
  RunCapture(
      "module top;\n"
      "  bit [1:0] a, b;\n"
      "  covergroup cg;\n"
      "    ca: coverpoint a { bins a0 = {0}; bins a1 = {1}; }\n"
      "    cb: coverpoint b { bins b0 = {0}; bins b1 = {1}; }\n"
      "    X: cross ca, cb {\n"
      "      ignore_bins ig = binsof(ca.a0) && binsof(cb.b1);\n"
      "      illegal_bins il = binsof(ca.a1) && binsof(cb.b0);\n"
      "    }\n"
      "  endgroup\n"
      "  cg c = new;\n"
      "  initial begin\n"
      "    a = 0; b = 1; c.sample();\n"
      "    a = 1; b = 0; c.sample();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "sampled values of cross 'X' fall in its illegal "
                            "bins 'il'",
                            14, "19.6.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(CovergroupInstanceSim, IllegalBinsOverEveryProductLeaveAZeroDenominator) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] a, b; int n, t; real r;\n"
                 "  covergroup cg;\n"
                 "    ca: coverpoint a { bins a0 = {0}; bins a1 = {1}; }\n"
                 "    cb: coverpoint b { bins b0 = {0}; bins b1 = {1}; }\n"
                 "    X: cross ca, cb { illegal_bins il = binsof(ca); }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  initial begin\n"
                 "    r = c.X.get_inst_coverage(n, t);\n"
                 "    $display(\"%0.2f %0d %0d\", r, n, t);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0.00 0 0\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

}  // namespace
