#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "simulator/coverage.h"

using namespace delta;

namespace {

TEST(Coverage, WildcardValueExpandsToContiguousGroup) {
  auto values = CoverageDB::ExpandWildcardValue(0b1100, 0b1100, 4);
  EXPECT_EQ(values, (std::vector<int64_t>{12, 13, 14, 15}));
}

TEST(Coverage, WildcardValueFixedAndWildBitExtremes) {
  EXPECT_EQ(CoverageDB::ExpandWildcardValue(0, 0, 2),
            (std::vector<int64_t>{0, 1, 2, 3}));
  EXPECT_EQ(CoverageDB::ExpandWildcardValue(0b101, 0b111, 3),
            (std::vector<int64_t>{5}));
}

TEST(Coverage, WildcardValueIgnoresBitsInWildcardPositions) {
  EXPECT_EQ(CoverageDB::ExpandWildcardValue(0b1111, 0b1100, 4),
            (std::vector<int64_t>{12, 13, 14, 15}));
}

TEST(Coverage, WildcardValueZeroWidthYieldsNothing) {
  EXPECT_TRUE(CoverageDB::ExpandWildcardValue(0, 0, 0).empty());
}

TEST(Coverage, WildcardTransitionExpandsLikeRangeList) {
  auto from = CoverageDB::ExpandWildcardValue(0b00, 0b10, 2);
  auto to = CoverageDB::ExpandWildcardValue(0b10, 0b10, 2);
  EXPECT_EQ(from, (std::vector<int64_t>{0, 1}));
  EXPECT_EQ(to, (std::vector<int64_t>{2, 3}));

  auto transitions = CoverageDB::ExpandSetTransition({from, to});
  EXPECT_EQ(transitions, (std::vector<std::vector<int64_t>>{
                             {0, 2}, {0, 3}, {1, 2}, {1, 3}}));
}

TEST(CovergroupInstanceSim, WildcardBinMatchesUnknownBitsBothWays) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  bit [2:0] v;\n"
          "  covergroup cg;\n"
          "    coverpoint v { wildcard bins w = {3'b1??}; bins z = {0}; }\n"
          "  endgroup\n"
          "  cg c = new;\n"
          "  initial begin\n"
          "    v = 3'b101; c.sample();\n"
          "    $display(\"cov=%0.2f\", c.get_inst_coverage());\n"
          "  end\n"
          "endmodule\n",
          f),
      "cov=50.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(Coverage, ASampleWithUnknownBitsMatchesNo2StateBin) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  logic [1:0] v;\n"
      "  logic [1:0] w = 2'bx1;\n"
      "  event e;\n"
      "  covergroup cg @(e);\n"
      "    cp: coverpoint v { bins z = {0}; bins t = {3}; }\n"
      "    cq: coverpoint w { bins o = {1}; bins t = {3}; }\n"
      "  endgroup\n"
      "  cg g = new;\n"
      "  initial begin\n"
      "    $display(\"%b %b\", v, w);\n"
      "    #1 -> e;\n"
      "    #1 $display(\"%0.2f %0.2f\", g.cp.get_inst_coverage(), "
      "g.cq.get_inst_coverage());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "xx x1\n0.00 0.00\n");
}

TEST(WildcardBinSim, XZAndQuestionDigitsMatchBothBitValues) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [3:0] v;\n"
                 "  covergroup cg;\n"
                 "    a: coverpoint v { wildcard bins x = {4'b11xx}; }\n"
                 "    b: coverpoint v { wildcard bins z = {4'b11zz}; }\n"
                 "    c: coverpoint v { wildcard bins r[] = {4'b11??}; }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  initial begin\n"
                 "    v = 11; c.sample();\n"
                 "    $display(\"%0.2f %0.2f %0.2f\", c.a.get_inst_coverage(), "
                 "c.b.get_inst_coverage(), c.c.get_inst_coverage());\n"
                 "    v = 14; c.sample();\n"
                 "    $display(\"%0.2f %0.2f %0.2f\", c.a.get_inst_coverage(), "
                 "c.b.get_inst_coverage(), c.c.get_inst_coverage());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0.00 0.00 0.00\n100.00 100.00 25.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(WildcardBinSim, AWildcardTransitionMatchesEachExpandedSequence) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  bit [1:0] w; int n, t;\n"
          "  covergroup cg;\n"
          "    d: coverpoint w { wildcard bins t = (2'b0x => 2'b1x); }\n"
          "    e: coverpoint w { wildcard bins ta[] = (2'b0x => 2'b1x); }\n"
          "  endgroup\n"
          "  cg c = new;\n"
          "  initial begin\n"
          "    w = 2; c.sample(); w = 1; c.sample();\n"
          "    $display(\"%0.2f %0.2f\", c.d.get_inst_coverage(), "
          "c.e.get_inst_coverage());\n"
          "    w = 3; c.sample();\n"
          "    $display(\"%0.2f %0.2f\", c.d.get_inst_coverage(), "
          "c.e.get_inst_coverage());\n"
          "    void'(c.get_inst_coverage(n, t));\n"
          "    $display(\"%0d %0d\", n, t);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0.00 0.00\n100.00 25.00\n2 5\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(WildcardBinSim, ASampleWithXOrZBitsCountsInNoWildcardBin) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  logic [3:0] v; int n, t;\n"
                       "  covergroup cg;\n"
                       "    coverpoint v { wildcard bins g = {4'b11??};\n"
                       "      wildcard bins h[] = {4'b0?1?}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin\n"
                       "    v = 4'b11x0; c.sample(); v = 4'b1z11; c.sample();\n"
                       "    v = 4'b0x10; c.sample();\n"
                       "    void'(c.get_inst_coverage(n, t));\n"
                       "    $display(\"%0d %0d\", n, t);\n"
                       "    v = 4'b1101; c.sample(); v = 4'b0110; c.sample();\n"
                       "    void'(c.get_inst_coverage(n, t));\n"
                       "    $display(\"%0d %0d\", n, t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 5\n2 5\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(WildcardBinSim, EachMatchingSampleAddsToTheBinsCount) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [3:0] v; real r1, r2;\n"
                       "  covergroup cg;\n"
                       "    cv: coverpoint v { option.at_least = 2;\n"
                       "      wildcard bins g = {4'b11??}; }\n"
                       "  endgroup\n"
                       "  cg c1 = new;\n"
                       "  cg c2 = new;\n"
                       "  initial begin\n"
                       "    v = 13; c1.sample(); v = 15; c1.sample();\n"
                       "    v = 13; c2.sample(); v = 11; c2.sample();\n"
                       "    r1 = c1.cv.get_inst_coverage();\n"
                       "    r2 = c2.cv.get_inst_coverage();\n"
                       "    $display(\"%0.2f %0.2f\", r1, r2);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "100.00 0.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

}  // namespace
