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

constexpr int kToggle = 23;

constexpr int kOk = static_cast<int>(CoverageStatus::kOk);
constexpr int kError = static_cast<int>(CoverageStatus::kError);
constexpr std::string_view kName = "run.cov";

int RunSave(SimFixture& f, int coverage_type, std::string_view name) {
  return RunCoverageSysCall(f, "$coverage_save", coverage_type, name);
}

CoverageControlState& Cov(SimFixture& f) {
  return f.ctx.GetCoverageControlState();
}

void KeepDatabasesIn(SimFixture& f, const ScratchDir& scratch) {
  Cov(f).SetDatabaseDirectory(scratch.dir.string());
  Cov(f).SetModuleDefinition("top", "top");
  Cov(f).SetAvailability("top", kToggle, CoverageAvailability::kFull);
}

TEST(CoverageSave, ASavedDatabaseOutlivesTheRunThatSavedIt) {
  ScratchDir scratch;
  {
    SimFixture first;
    KeepDatabasesIn(first, scratch);
    Cov(first).SetCoveredItems("top", kToggle, 6);
    Cov(first).SetCoveredItems("top.inner", kToggle, 1);
    ASSERT_EQ(RunSave(first, kToggle, kName), kOk);
  }
  SimFixture later;
  KeepDatabasesIn(later, scratch);

  EXPECT_EQ(RunMerge(later, kToggle, kName), kOk);
  EXPECT_EQ(Cov(later).CoverageGet("top", kToggle, false), 6);
  EXPECT_EQ(Cov(later).CoverageGet("top", kToggle), 7);
}

TEST(CoverageSave, ARunWithNoDatabaseDirectorySavesBesideRunsThatKeepFiles) {
  constexpr std::string_view kOwn = "own.cov";
  ScratchDir scratch;
  {
    SimFixture filed;
    KeepDatabasesIn(filed, scratch);
    Cov(filed).SetCoveredItems("top", kToggle, 4);
    ASSERT_EQ(RunSave(filed, kToggle, kName), kOk);
  }
  {
    SimFixture f;
    Cov(f).SetModuleDefinition("top", "top");
    Cov(f).SetAvailability("top", kToggle, CoverageAvailability::kFull);
    Cov(f).SetCoveredItems("top", kToggle, 6);

    EXPECT_EQ(RunMerge(f, kToggle, kOwn), kError);
    EXPECT_EQ(RunSave(f, kToggle, kOwn), kOk);
    Cov(f).SetCoveredItems("top", kToggle, 2);
    EXPECT_EQ(RunMerge(f, kToggle, "other.cov"), kError);
    EXPECT_EQ(Cov(f).CoverageGet("top", kToggle), 2);
    EXPECT_EQ(RunMerge(f, kToggle, kOwn), kOk);
    EXPECT_EQ(Cov(f).CoverageGet("top", kToggle), 6);
  }
  SimFixture later;
  KeepDatabasesIn(later, scratch);
  EXPECT_EQ(RunMerge(later, kToggle, kName), kOk);
  EXPECT_EQ(Cov(later).CoverageGet("top", kToggle), 4);
}

TEST(CoverageSave, ADatabaseThatCannotBeWrittenIsAnError) {
  ScratchDir scratch;
  SimFixture f;
  KeepDatabasesIn(f, scratch);
  Cov(f).SetDatabaseDirectory((scratch.dir / "absent").string());

  EXPECT_EQ(RunSave(f, kToggle, kName), kError);
  EXPECT_EQ(RunMerge(f, kToggle, kName), kError);
}

TEST(CoverageSave, AFailedSaveRemovesTheEntryForTheName) {
  ScratchDir scratch;
  SimFixture f;
  KeepDatabasesIn(f, scratch);
  const std::filesystem::path kEntry = scratch.dir / std::string(kName);
  ASSERT_EQ(RunSave(f, kToggle, kName), kOk);
  ASSERT_TRUE(std::filesystem::exists(kEntry));
  ASSERT_EQ(RunMerge(f, kToggle, kName), kOk);
  std::filesystem::remove(kEntry);
  std::filesystem::create_symlink(scratch.dir / "absent" / "run.cov", kEntry);

  EXPECT_EQ(RunSave(f, kToggle, kName), kError);
  EXPECT_FALSE(std::filesystem::is_symlink(kEntry));
  EXPECT_EQ(RunMerge(f, kToggle, kName), kError);
}

TEST(CoverageSave, AFailedSaveUsedDirectlyIsNegative) {
  ScratchDir scratch;
  SimFixture f;
  Cov(f).SetDatabaseDirectory((scratch.dir / "absent").string());
  const std::string kOut = RunCapture(
      "module top;\n"
      "  logic x = 0;\n"
      "  initial begin\n"
      "    x = 1;\n"
      "    $display(\"%0d %0d\", $coverage_save(23, \"d.cov\"),\n"
      "             $coverage_save(23, \"d.cov\") < 0);\n"
      "    if ($coverage_save(23, \"d.cov\") < 0) $display(\"below\");\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(kOut, "-1 1\nbelow\n");
}

}  // namespace
