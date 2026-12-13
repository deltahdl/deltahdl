#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "simulator/coverage.h"
#include "simulator/coverage_types.h"

using namespace delta;

namespace {

TEST(CrossCoverage, DenominatorZeroDetection) {
  CrossCover empty;
  empty.name = "empty";
  EXPECT_TRUE(CoverageDB::CrossCoverageDenominatorZero(&empty));

  CrossCover filled;
  filled.name = "filled";
  CrossBin bin;
  bin.name = "<0,0>";
  bin.value_sets = {{0}, {0}};
  filled.bins.push_back(bin);
  EXPECT_FALSE(CoverageDB::CrossCoverageDenominatorZero(&filled));
}

TEST(CrossCoverage, ZeroDenominatorNonzeroWeightReturnsZero) {
  CrossCover cross;
  cross.name = "x";
  cross.option.weight = 1;
  EXPECT_DOUBLE_EQ(CoverageDB::GetCrossCoverage(&cross), 0.0);
}

TEST(CrossCoverage, ZeroDenominatorZeroWeightReturns100) {
  CrossCover cross;
  cross.name = "x";
  cross.option.weight = 0;
  EXPECT_DOUBLE_EQ(CoverageDB::GetCrossCoverage(&cross), 100.0);
}

TEST(CrossCoverage, ZeroDenominatorTwoArgReportsZeroCounts) {
  CrossCover cross;
  cross.name = "x";

  int32_t covered = -1;
  int32_t total = -1;
  CoverageDB::GetCrossCoverage(&cross, covered, total);
  EXPECT_EQ(covered, 0);
  EXPECT_EQ(total, 0);
}

TEST(CrossCoverage, TwoArgReportsCoveredAndDenominator) {
  CrossCover cross;
  cross.name = "x";
  CrossBin hit;
  hit.name = "<0,0>";
  hit.value_sets = {{0}, {0}};
  hit.hit_count = 1;
  cross.bins.push_back(hit);
  CrossBin miss;
  miss.name = "<1,1>";
  miss.value_sets = {{1}, {1}};
  cross.bins.push_back(miss);

  int32_t covered = -1;
  int32_t total = -1;
  CoverageDB::GetCrossCoverage(&cross, covered, total);
  EXPECT_EQ(covered, 1);
  EXPECT_EQ(total, 2);
}

TEST(CrossCoverage, UncoveredCrossWithZeroWeightReportsZero) {
  CrossCover cross;
  cross.name = "x";
  cross.option.weight = 0;
  CrossBin b0;
  b0.name = "<0,0>";
  b0.value_sets = {{0}, {0}};
  cross.bins.push_back(b0);
  CrossBin b1;
  b1.name = "<1,1>";
  b1.value_sets = {{1}, {1}};
  cross.bins.push_back(b1);

  EXPECT_DOUBLE_EQ(CoverageDB::GetCrossCoverage(&cross), 0.0);
}

std::string RunSource(const std::string& src) {
  SimFixture f;
  return RunCapture(src, f);
}

TEST(CrossCoverageSim, IllegalBinsProductsLeaveTheDenominator) {
  EXPECT_EQ(
      RunSource(
          "module t;\n"
          "  bit [1:0] a, b;\n"
          "  int n, m;\n"
          "  covergroup cg;\n"
          "    pa: coverpoint a { bins x[] = {[0:1]}; }\n"
          "    pb: coverpoint b { bins y[] = {[0:1]}; }\n"
          "    xy: cross pa, pb {\n"
          "      illegal_bins il = binsof(pa) intersect {1};\n"
          "    }\n"
          "  endgroup\n"
          "  cg c = new;\n"
          "  initial begin\n"
          "    a = 0; b = 0; c.sample();\n"
          "    void'(c.xy.get_inst_coverage(n, m));\n"
          "    $display(\"%0.2f %0d %0d\", c.xy.get_inst_coverage(), n, m);\n"
          "  end\n"
          "endmodule\n"),
      "50.00 1 2\n");
}

TEST(CrossCoverageSim, AFullyIgnoredCrossReadsZeroAndZeroCounts) {
  EXPECT_EQ(
      RunSource(
          "module t;\n"
          "  bit [1:0] a, b;\n"
          "  int n, m;\n"
          "  covergroup cg;\n"
          "    pa: coverpoint a { bins x[] = {[0:1]}; }\n"
          "    pb: coverpoint b { bins y[] = {[0:1]}; }\n"
          "    xy: cross pa, pb { ignore_bins all = binsof(pa); }\n"
          "  endgroup\n"
          "  cg c = new;\n"
          "  initial begin\n"
          "    a = 0; b = 0; c.sample();\n"
          "    void'(c.xy.get_inst_coverage(n, m));\n"
          "    $display(\"%0.2f %0d %0d\", c.xy.get_inst_coverage(), n, m);\n"
          "  end\n"
          "endmodule\n"),
      "0.00 0 0\n");
}

TEST(CrossCoverageSim, OverlappingUserBinsOverEveryProductLeaveNoAutoBin) {
  EXPECT_EQ(
      RunSource("module t;\n"
                "  bit a, b;\n"
                "  int n, m;\n"
                "  covergroup cg;\n"
                "    pa: coverpoint a;\n"
                "    pb: coverpoint b;\n"
                "    ab: cross pa, pb {\n"
                "      bins a0 = binsof(pa) intersect {0};\n"
                "      bins all = binsof(pa);\n"
                "    }\n"
                "  endgroup\n"
                "  cg c = new;\n"
                "  initial begin\n"
                "    a = 1; b = 0; c.sample();\n"
                "    void'(c.ab.get_inst_coverage(n, m));\n"
                "    $display(\"%0.2f %0d %0d\", c.ab.get_inst_coverage(), n, "
                "m);\n"
                "  end\n"
                "endmodule\n"),
      "50.00 1 2\n");
}

}  // namespace
