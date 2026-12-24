#include <gtest/gtest.h>

#include <filesystem>
#include <string>
#include <string_view>

#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"
#include "helpers_coverage_syscall.h"
#include "simulator/coverage_control.h"

using namespace delta;

namespace {

constexpr int kAssertion = 20;
constexpr int kToggle = 23;

constexpr int kOk = static_cast<int>(CoverageStatus::kOk);
constexpr int kError = static_cast<int>(CoverageStatus::kError);
constexpr int kNoCov = static_cast<int>(CoverageStatus::kNoCoverage);

constexpr std::string_view kName = "run.cov";

CoverageControlState& Cov(SimFixture& f) {
  return f.ctx.GetCoverageControlState();
}

void FindDatabasesIn(SimFixture& f, const ScratchDir& scratch,
                     const std::string& definition) {
  Cov(f).SetDatabaseDirectory(scratch.dir.string());
  Cov(f).SetModuleDefinition("top", definition);
}

TEST(CoverageMerge, ADatabaseFileOfThisDesignIsMerged) {
  ScratchDir scratch;
  scratch.Write(std::string(kName),
                "deltahdl-coverage-database 1\n"
                "instance top top\n"
                "type 23\n"
                "covered top 23 4\n");
  SimFixture f;
  FindDatabasesIn(f, scratch, "top");

  EXPECT_EQ(RunMerge(f, kAssertion, kName), kNoCov);
  EXPECT_EQ(RunMerge(f, kToggle, kName), kOk);
  EXPECT_EQ(Cov(f).CoverageGet("top", kToggle), 4);
}

TEST(CoverageMerge, AMergeLoadsOnlyTheTypeItNamesOfADatabaseOfTwo) {
  ScratchDir scratch;
  scratch.Write(std::string(kName),
                "deltahdl-coverage-database 1\n"
                "instance top top\n"
                "type 20\n"
                "type 23\n"
                "covered top 20 3\n"
                "covered top 23 6\n");
  SimFixture f;
  FindDatabasesIn(f, scratch, "top");

  EXPECT_EQ(RunMerge(f, kToggle, kName), kOk);
  EXPECT_EQ(Cov(f).CoverageGet("top", kToggle), 6);
  EXPECT_EQ(Cov(f).CoverageGet("top", kAssertion), kNoCov);

  EXPECT_EQ(RunMerge(f, kAssertion, kName), kOk);
  EXPECT_EQ(Cov(f).CoverageGet("top", kAssertion), 3);
}

TEST(CoverageMerge, ADatabaseFileOfAnotherDesignIsAnErrorAndLoadsNothing) {
  ScratchDir scratch;
  scratch.Write(std::string(kName),
                "deltahdl-coverage-database 1\n"
                "instance top top\n"
                "type 23\n"
                "covered top 23 6\n");
  SimFixture f;
  FindDatabasesIn(f, scratch, "other");

  EXPECT_EQ(RunMerge(f, kToggle, kName), kError);
  EXPECT_EQ(Cov(f).CoverageGet("top", kToggle), kNoCov);
}

TEST(CoverageMerge, AFileThatIsNoDatabaseIsAnError) {
  ScratchDir scratch;
  scratch.Write("empty.cov", "");
  scratch.Write("text.cov", "a note\n");
  scratch.Write("broken.cov", "deltahdl-coverage-database 1\ntype x\n");
  scratch.Write("cut.cov", "deltahdl-coverage-database 1\ncovered top\n");
  SimFixture f;
  FindDatabasesIn(f, scratch, "top");

  EXPECT_EQ(RunMerge(f, kToggle, "empty.cov"), kError);
  EXPECT_EQ(RunMerge(f, kToggle, "text.cov"), kError);
  EXPECT_EQ(RunMerge(f, kToggle, "broken.cov"), kError);
  EXPECT_EQ(RunMerge(f, kToggle, "cut.cov"), kError);
}

}  // namespace
