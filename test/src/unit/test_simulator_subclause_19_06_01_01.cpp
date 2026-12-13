#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "fixture_simulator.h"
#include "simulator/coverage.h"
#include "simulator/coverage_types.h"

using namespace delta;

namespace {

CoverBin MakeTransitionBin(const std::string& name,
                           std::vector<std::vector<int64_t>> sequences) {
  CoverBin b;
  b.name = name;
  b.kind = CoverBinKind::kTransition;
  b.transitions = std::move(sequences);
  return b;
}

CoverBin MakeValueBin(const std::string& name, std::vector<int64_t> values) {
  CoverBin b;
  b.name = name;
  b.values = std::move(values);
  return b;
}

TEST(Coverage, BinsofUsesTransitionLastValue) {
  CoverBin t = MakeTransitionBin("t", {{1, 2, 3}});
  EXPECT_EQ(CoverageDB::BinsofBinValues(t), (std::vector<int64_t>{3}));

  CoverBin v = MakeValueBin("v", {7, 8});
  EXPECT_EQ(CoverageDB::BinsofBinValues(v), (std::vector<int64_t>{7, 8}));
}

TEST(Coverage, MultiSequenceTransitionBinYieldsEachLastValue) {
  CoverBin t = MakeTransitionBin("t", {{1, 2}, {5, 9}, {3}});
  EXPECT_EQ(CoverageDB::BinsofBinValues(t), (std::vector<int64_t>{2, 9, 3}));
}

TEST(Coverage, EmptyTransitionSequenceYieldsNoValue) {
  CoverBin t = MakeTransitionBin("t", {{}});
  EXPECT_TRUE(CoverageDB::BinsofBinValues(t).empty());
}

TEST(CovergroupInstanceSim,
     BinsofOverATransitionBinFromSourceUsesItsLastValue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  bit [1:0] v, w; int n, t;\n"
                 "  covergroup cg;\n"
                 "    cv: coverpoint v { bins tr = (1 => 2 => 3);\n"
                 "      bins z = {0}; }\n"
                 "    cw: coverpoint w { bins w0 = {0}; bins w1 = {1}; }\n"
                 "    xl: cross cv, cw {\n"
                 "      option.cross_retain_auto_bins = 0;\n"
                 "      bins last = binsof(cv) intersect {3};\n"
                 "    }\n"
                 "    xm: cross cv, cw {\n"
                 "      option.cross_retain_auto_bins = 0;\n"
                 "      bins mid = binsof(cv) intersect {2};\n"
                 "    }\n"
                 "  endgroup\n"
                 "  cg c = new;\n"
                 "  initial begin\n"
                 "    w = 1; v = 1; c.sample(); v = 2; c.sample();\n"
                 "    v = 3; c.sample();\n"
                 "    void'(c.xl.get_inst_coverage(n, t));\n"
                 "    $display(\"%0d %0d\", n, t);\n"
                 "    void'(c.xm.get_inst_coverage(n, t));\n"
                 "    $display(\"%0d %0d\", n, t);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1\n0 0\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim, BinsofUsesTheLastValueOfEachSequenceOfABin) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  bit [3:0] v; bit w; int n, t;\n"
          "  covergroup cg;\n"
          "    cv: coverpoint v { bins tr = (1 => 2 => 3);\n"
          "      bins t2 = (4 => 5), (7 => 8 => 9); bins z = {0}; }\n"
          "    cw: coverpoint w { bins w0 = {0}; bins w1 = {1}; }\n"
          "    s1: cross cv, cw { bins s = binsof(cv.tr) intersect {3}; }\n"
          "    s2: cross cv, cw { bins s = ! binsof(cv) intersect {2}; }\n"
          "    s3: cross cv, cw { bins s = binsof(cv) intersect {5}; }\n"
          "    s4: cross cv, cw { bins s = binsof(cv.t2) intersect {9}; }\n"
          "    s5: cross cv, cw {\n"
          "      bins s = binsof(cv) intersect {7, 8} || binsof(cv.z);\n"
          "    }\n"
          "  endgroup\n"
          "  cg c = new;\n"
          "  initial begin\n"
          "    void'(c.s1.get_inst_coverage(n, t)); $write(\"%0d \", t);\n"
          "    void'(c.s2.get_inst_coverage(n, t)); $write(\"%0d \", t);\n"
          "    void'(c.s3.get_inst_coverage(n, t)); $write(\"%0d \", t);\n"
          "    void'(c.s4.get_inst_coverage(n, t)); $write(\"%0d \", t);\n"
          "    void'(c.s5.get_inst_coverage(n, t)); $display(\"%0d\", t);\n"
          "  end\n"
          "endmodule\n",
          f),
      "5 1 5 5 5\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

}  // namespace
