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
