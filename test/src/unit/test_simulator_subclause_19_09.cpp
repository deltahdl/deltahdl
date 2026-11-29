#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"
#include "simulator/coverage.h"
#include "simulator/coverage_types.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(Coverage, LoadedCoverageAddsItsBinCountsToTheLiveInstance) {
  CoverageDB db;
  auto* g = db.CreateGroup("cg");
  g->type_name = "cg";
  auto* cp = CoverageDB::AddCoverPoint(g, "x");
  CoverBin b0;
  b0.name = "b0";
  b0.values = {0};
  CoverageDB::AddBin(cp, b0);
  CoverBin b1;
  b1.name = "b1";
  b1.values = {1};
  CoverageDB::AddBin(cp, b1);
  db.Sample(g, {{"x", 0}});

  CoverGroup loaded;
  loaded.name = "cg";
  loaded.type_name = "cg";
  loaded.sample_count = 1;
  CoverPoint lcp;
  lcp.name = "x";
  CoverBin lb0;
  lb0.name = "b0";
  lb0.values = {0};
  lcp.bins.push_back(lb0);
  CoverBin lb1 = lb0;
  lb1.name = "b1";
  lb1.values = {1};
  lb1.hit_count = 1;
  lcp.bins.push_back(lb1);
  loaded.coverpoints.push_back(lcp);

  db.MergeCumulativeCoverage({loaded});

  EXPECT_DOUBLE_EQ(db.GetGlobalCoverage(), 100.0);
  EXPECT_EQ(db.FindGroup("cg")->sample_count, 1u);
  EXPECT_DOUBLE_EQ(CoverageDB::GetCoverage(db.FindGroup("cg")), 50.0);
  ASSERT_NE(db.LoadedCoverageOf("cg"), nullptr);
}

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

TEST(Coverage, LoadCumulativeCoverageEmptyIsNoOp) {
  CoverageDB db;
  auto* g = db.CreateGroup("cg");
  CoverageDB::AddCoverPoint(g, "x");
  g->sample_count = 5;

  db.MergeCumulativeCoverage({});

  EXPECT_EQ(db.GroupCount(), 1u);
  EXPECT_EQ(db.FindGroup("cg")->sample_count, 5u);
}

TEST(Coverage, LoadCumulativeCoverageLeavesTheLiveInstanceAsItWas) {
  CoverageDB db;
  auto* g = db.CreateGroup("cg");
  CoverageDB::AddCoverPoint(g, "x");
  CrossCover live_cross;
  live_cross.name = "xy";
  CrossBin live_bin;
  live_bin.name = "cb";
  live_bin.hit_count = 1;
  live_cross.bins.push_back(live_bin);
  CoverageDB::AddCross(g, live_cross);

  CoverGroup loaded;
  loaded.name = "cg";
  loaded.type_name = "cg";
  CoverPoint lcp;
  lcp.name = "y";
  loaded.coverpoints.push_back(lcp);
  CrossCover loaded_cross = live_cross;
  loaded_cross.bins[0].hit_count = 4;
  loaded.crosses.push_back(loaded_cross);

  db.MergeCumulativeCoverage({loaded});

  auto* live = db.FindGroup("cg");
  ASSERT_EQ(live->coverpoints.size(), 1u);
  EXPECT_EQ(live->crosses.at(0).bins.at(0).hit_count, 1u);
  const CoverGroup* kept = db.LoadedCoverageOf("cg");
  ASSERT_NE(kept, nullptr);
  EXPECT_EQ(kept->coverpoints.at(0).name, "y");
  EXPECT_EQ(kept->crosses.at(0).bins.at(0).hit_count, 4u);
}

TEST(Coverage, GetCoverageAggregatesAcrossTypes) {
  CoverageDB db;

  auto* a = db.CreateGroup("cg_a");
  auto* acp = CoverageDB::AddCoverPoint(a, "x");
  CoverBin ab0;
  ab0.name = "b0";
  ab0.values = {0};
  CoverageDB::AddBin(acp, ab0);
  CoverBin ab1;
  ab1.name = "b1";
  ab1.values = {1};
  CoverageDB::AddBin(acp, ab1);
  db.Sample(a, {{"x", 0}});
  db.Sample(a, {{"x", 1}});

  auto* b = db.CreateGroup("cg_b");
  auto* bcp = CoverageDB::AddCoverPoint(b, "y");
  CoverBin bb0;
  bb0.name = "b0";
  bb0.values = {0};
  CoverageDB::AddBin(bcp, bb0);
  CoverBin bb1;
  bb1.name = "b1";
  bb1.values = {1};
  CoverageDB::AddBin(bcp, bb1);
  db.Sample(b, {{"y", 0}});

  EXPECT_DOUBLE_EQ(db.GetGlobalCoverage(), 75.0);
}

TEST(Coverage, LoadCumulativeCoverageHandlesMultipleTypes) {
  CoverageDB db;
  auto* a = db.CreateGroup("cg_a");
  a->sample_count = 1;
  auto* b = db.CreateGroup("cg_b");
  b->sample_count = 2;

  CoverGroup la;
  la.name = "cg_a";
  la.type_name = "cg_a";
  la.sample_count = 10;
  CoverGroup lb;
  lb.name = "cg_b";
  lb.type_name = "cg_b";
  lb.sample_count = 20;
  db.MergeCumulativeCoverage({la, lb});

  EXPECT_EQ(db.FindGroup("cg_a")->sample_count, 1u);
  EXPECT_EQ(db.FindGroup("cg_b")->sample_count, 2u);
  ASSERT_NE(db.LoadedCoverageOf("cg_a"), nullptr);
  ASSERT_NE(db.LoadedCoverageOf("cg_b"), nullptr);
  EXPECT_EQ(db.LoadedCoverageOf("cg_a")->sample_count, 10u);
  EXPECT_EQ(db.LoadedCoverageOf("cg_b")->sample_count, 20u);
}

TEST(Coverage, GetCoverageSyscallEmptyDesignReturnsOneHundred) {
  const std::string kSrc =
      "module t;\n"
      "  real cov;\n"
      "  initial cov = $get_coverage();\n"
      "endmodule\n";
  EXPECT_DOUBLE_EQ(RunAndGetReal(kSrc, "cov"), 100.0);
}

TEST(Coverage, SetCoverageDbNameSyscallRecordsName) {
  const std::string kSrc =
      "module t;\n"
      "  initial $set_coverage_db_name(\"cov_out.dat\");\n"
      "endmodule\n";
  SimFixture f;
  auto* design = ElaborateSrc(kSrc, f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  f.ctx.RunFinalBlocks();
  EXPECT_EQ(f.ctx.CoverageData().CoverageDbName(), "cov_out.dat");
}

TEST(Coverage, SetCoverageDbNameSyscallFileNameFromStringVar) {
  const std::string kSrc =
      "module t;\n"
      "  string f;\n"
      "  initial begin\n"
      "    f = \"cov_var.dat\";\n"
      "    $set_coverage_db_name(f);\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  auto* design = ElaborateSrc(kSrc, f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  f.ctx.RunFinalBlocks();
  EXPECT_EQ(f.ctx.CoverageData().CoverageDbName(), "cov_var.dat");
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
