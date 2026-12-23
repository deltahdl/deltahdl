#include <gtest/gtest.h>

#include <cstdint>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"
#include "simulator/coverage.h"
#include "simulator/coverage_types.h"

using namespace delta;

namespace {

TEST(Coverage, LoadedRecordsOfOneTypeUniteByName) {
  CoverageDB db;
  CoverGroup first;
  first.name = "g";
  first.type_name = "cg";
  first.sample_count = 1;
  CoverPoint x;
  x.name = "x";
  CoverBin b0;
  b0.name = "b0";
  b0.hit_count = 1;
  x.bins.push_back(b0);
  first.coverpoints.push_back(x);
  CoverGroup second = first;
  second.name = "h";
  second.sample_count = 2;
  second.coverpoints[0].bins[0].hit_count = 2;
  CoverBin b1;
  b1.name = "b1";
  b1.hit_count = 4;
  second.coverpoints[0].bins.push_back(b1);
  CoverPoint y;
  y.name = "y";
  second.coverpoints.push_back(y);
  CrossCover xy;
  xy.name = "xy";
  CrossBin cb;
  cb.name = "cb";
  cb.hit_count = 5;
  xy.bins.push_back(cb);
  second.crosses.push_back(xy);
  CoverGroup third = second;
  third.coverpoints.clear();

  db.MergeCumulativeCoverage({first, second});
  db.MergeCumulativeCoverage({third});

  const CoverGroup* cumulative = db.LoadedCoverageOf("cg");
  ASSERT_NE(cumulative, nullptr);
  EXPECT_EQ(cumulative->sample_count, 5u);
  ASSERT_EQ(cumulative->coverpoints.size(), 2u);
  ASSERT_EQ(cumulative->coverpoints[0].bins.size(), 2u);
  EXPECT_EQ(cumulative->coverpoints[0].bins[0].hit_count, 3u);
  EXPECT_EQ(cumulative->coverpoints[0].bins[1].hit_count, 4u);
  EXPECT_EQ(cumulative->coverpoints[1].name, "y");
  ASSERT_EQ(cumulative->crosses.size(), 1u);
  EXPECT_EQ(cumulative->crosses[0].bins.at(0).hit_count, 10u);
}

TEST(Coverage, ALoadedRecordOfNoTypeStandsAlone) {
  CoverageDB db;
  auto* g = db.CreateGroup("cg");
  auto* cp = CoverageDB::AddCoverPoint(g, "x");
  CoverBin b0;
  b0.name = "b0";
  b0.values = {0};
  CoverageDB::AddBin(cp, b0);
  CoverGroup loaded;
  loaded.name = "cg";
  CoverPoint lcp;
  lcp.name = "x";
  CoverBin lb0 = b0;
  lb0.hit_count = 1;
  lcp.bins.push_back(lb0);
  loaded.coverpoints.push_back(lcp);
  CoverGroup again = loaded;

  db.MergeCumulativeCoverage({loaded, again});

  EXPECT_EQ(db.LoadedCoverageOf(""), nullptr);
  EXPECT_DOUBLE_EQ(db.GetGlobalCoverage(), 200.0 / 3.0);
}

CoverBin CountedBin(std::string name, uint64_t hits) {
  CoverBin bin;
  bin.name = std::move(name);
  bin.values = {0};
  bin.hit_count = hits;
  return bin;
}

CoverPoint PointOf(std::string name, const std::vector<CoverBin>& bins) {
  CoverPoint point;
  point.name = std::move(name);
  point.bins.assign(bins.begin(), bins.end());
  return point;
}

CoverGroup RecordOf(std::string type, const std::vector<CoverPoint>& points) {
  CoverGroup record;
  record.name = "g";
  record.type_name = std::move(type);
  record.coverpoints.assign(points.begin(), points.end());
  return record;
}

TEST(Coverage, ASavedDatabaseHoldsWhatALaterRunLoads) {
  CoverageDB first;
  CoverGroup* typed = first.CreateGroup("g");
  typed->type_name = "cg";
  typed->sample_count = 3;
  CoverPoint* x = CoverageDB::AddCoverPoint(typed, "x");
  CoverBin lo = CountedBin("lo", 2);
  lo.values = {7};
  CoverageDB::AddBin(x, lo);
  CoverBin step = CountedBin("step", 1);
  step.values.clear();
  CoverageDB::AddBin(x, step);
  CrossCover xy;
  xy.name = "xy";
  CrossBin corner;
  corner.name = "<lo,step>";
  corner.hit_count = 4;
  xy.bins.push_back(corner);
  CoverageDB::AddCross(typed, xy);
  first.CreateGroup("plain");
  std::stringstream saved;
  first.SaveCoverageDb(saved);

  CoverageDB second;
  ASSERT_TRUE(second.LoadCoverageDb(saved));

  EXPECT_EQ(second.LoadedCoverageOf("dg"), nullptr);
  const CoverGroup* loaded = second.LoadedCoverageOf("cg");
  ASSERT_NE(loaded, nullptr);
  EXPECT_EQ(loaded->sample_count, 3u);
  ASSERT_EQ(loaded->coverpoints.size(), 1u);
  EXPECT_EQ(loaded->coverpoints[0].name, "x");
  ASSERT_EQ(loaded->coverpoints[0].bins.size(), 2u);
  EXPECT_EQ(loaded->coverpoints[0].bins[0].name, "lo");
  EXPECT_EQ(loaded->coverpoints[0].bins[0].values, std::vector<int64_t>{7});
  EXPECT_EQ(loaded->coverpoints[0].bins[0].hit_count, 2u);
  EXPECT_EQ(loaded->coverpoints[0].bins[1].hit_count, 1u);
  ASSERT_EQ(loaded->crosses.size(), 1u);
  EXPECT_EQ(loaded->crosses[0].name, "xy");
  ASSERT_EQ(loaded->crosses[0].bins.size(), 1u);
  EXPECT_EQ(loaded->crosses[0].bins[0].name, "<lo,step>");
  EXPECT_EQ(loaded->crosses[0].bins[0].hit_count, 4u);
  std::ostringstream resaved;
  second.SaveCoverageDb(resaved);
  EXPECT_EQ(resaved.str(), saved.str());
}

TEST(Coverage, ARecordOutOfPlaceOrCutShortLoadsNothing) {
  for (const std::string kText :
       {"CR x\n", "XBIN b 1\n", "CG g 1\nXBIN b 1\n", "CG g 1\nCR",
        "CG g 1\nCR x\nXBIN b", "CG g", "TY cg\n", "CG g 1\nTY", "CP x\n",
        "CG g 1\nCP", "BIN b 0 1\n", "CG g 1\nBIN b 0 1\n",
        "CG g 1\nCP x\nBIN b 0", "CG g 1\nPT x\n"}) {
    CoverageDB db;
    std::istringstream in(kText);
    EXPECT_FALSE(db.LoadCoverageDb(in)) << kText;
    std::ostringstream kept;
    db.SaveCoverageDb(kept);
    EXPECT_EQ(kept.str(), "") << kText;
  }
}

TEST(Coverage, LoadedCountsJoinTheirTypeAndATypeNotBuiltStandsAlone) {
  CoverageDB db;
  CoverGroup* live = db.CreateGroup("g");
  live->type_name = "cg";
  CoverPoint* x = CoverageDB::AddCoverPoint(live, "x");
  CoverageDB::AddBin(x, CountedBin("b0", 0));
  CoverageDB::AddBin(x, CountedBin("b1", 0));

  db.MergeCumulativeCoverage(
      {RecordOf("cg",
                {PointOf("x", {CountedBin("b0", 1), CountedBin("gone", 1)}),
                 PointOf("dropped", {CountedBin("c0", 1)})}),
       RecordOf("dg", {PointOf("y", {CountedBin("d0", 1)})})});

  EXPECT_DOUBLE_EQ(db.GetGlobalCoverage(), 75.0);
}

TEST(Coverage, TheLastNameSetIsTheFileTheRunSavesInto) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  string s = \"second.db\";\n"
      "  initial begin\n"
      "    $set_coverage_db_name(\"first.db\");\n"
      "    $set_coverage_db_name(s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
  EXPECT_EQ(f.ctx.CoverageData().CoverageDbName(), "second.db");
}

std::string CoverageWithB1Loaded(const std::string& type_option) {
  SimFixture f;
  f.ctx.CoverageData().MergeCumulativeCoverage({RecordOf(
      "cg", {PointOf("x", {CountedBin("b1", 1), CountedBin("b2", 0)})})});
  return RunCapture(
      "module t;\n"
      "  bit [1:0] x;\n"
      "  covergroup cg;\n" +
          type_option +
          "    coverpoint x { bins b1 = {1}; bins b2 = {2}; }\n"
          "  endgroup\n"
          "  cg g = new;\n"
          "  initial begin\n"
          "    $display(\"%0.2f %0.2f\", cg::get_coverage(),\n"
          "             g.get_inst_coverage());\n"
          "    x = 2; g.sample();\n"
          "    $display(\"%0.2f %0.2f\", cg::get_coverage(),\n"
          "             g.get_inst_coverage());\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(Coverage, LoadedCountsTakePartInTheCoverageOfTheirType) {
  EXPECT_EQ(CoverageWithB1Loaded(""), "50.00 0.00\n100.00 50.00\n");
  EXPECT_EQ(CoverageWithB1Loaded("    type_option.merge_instances = 1;\n"),
            "50.00 50.00\n100.00 100.00\n");
}

std::string TypeQueriesWithoutAnInstance(SimFixture& f) {
  return RunCapture(
      "module t;\n"
      "  bit [1:0] v; int n = 7, m = 7, p = 7, q = 7;\n"
      "  covergroup cg;\n"
      "    x: coverpoint v { bins b1 = {1}; bins b2 = {2}; }\n"
      "  endgroup\n"
      "  initial begin\n"
      "    $display(\"%0.2f\", cg::get_coverage(n, m));\n"
      "    $display(\"%0.2f\", cg::x::get_coverage(p, q));\n"
      "    $display(\"%0d/%0d %0d/%0d\", n, m, p, q);\n"
      "  end\n"
      "endmodule\n",
      f);
}

TEST(Coverage, ATypeNothingHasBuiltGivesItsLoadedCoverage) {
  SimFixture loaded;
  loaded.ctx.CoverageData().MergeCumulativeCoverage({RecordOf(
      "cg", {PointOf("x", {CountedBin("b1", 1), CountedBin("b2", 0)})})});
  EXPECT_EQ(TypeQueriesWithoutAnInstance(loaded), "50.00\n50.00\n1/2 1/2\n");
  EXPECT_EQ(loaded.diag.ErrorCount(), 0u);

  SimFixture bare;
  EXPECT_EQ(TypeQueriesWithoutAnInstance(bare), "0.00\n0.00\n0/0 0/0\n");
  EXPECT_EQ(bare.diag.ErrorCount(), 0u);
}

TEST(Coverage, GetCoverageSyscallEmptyDesignReturnsOneHundred) {
  const std::string kSrc =
      "module t;\n"
      "  real cov;\n"
      "  initial cov = $get_coverage();\n"
      "endmodule\n";
  EXPECT_DOUBLE_EQ(RunAndGetReal(kSrc, "cov"), 100.0);
}

TEST(Coverage, GetCoverageOfLiveTypesHittingNoBinIsZero) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit [1:0] x;\n"
                       "  covergroup cg;\n"
                       "    coverpoint x { bins b[] = {[1:3]}; }\n"
                       "  endgroup\n"
                       "  covergroup dg;\n"
                       "    coverpoint x { bins b = {2}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  dg d = new;\n"
                       "  initial begin\n"
                       "    c.sample(); d.sample();\n"
                       "    $display(\"%0.2f\", $get_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0.00\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(Coverage, GetCoverageAveragesLiveTypesFromSource) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit [1:0] x;\n"
                       "  covergroup cg;\n"
                       "    coverpoint x { bins b[] = {[0:1]}; }\n"
                       "  endgroup\n"
                       "  covergroup dg;\n"
                       "    coverpoint x { bins b[] = {[0:3]}; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  dg d = new;\n"
                       "  initial begin\n"
                       "    c.sample(); d.sample();\n"
                       "    $display(\"%0.2f\", $get_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "37.50\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

}  // namespace
