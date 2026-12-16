#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "builders_systask.h"
#include "fixture_simulator.h"
#include "helpers_coverage_syscall.h"
#include "simulator/coverage_control.h"
#include "simulator/evaluation.h"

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

void SaveTogglesThenClearThem(SimFixture& f) {
  Cov(f).SetAvailability("top.dut", kToggle, CoverageAvailability::kFull);
  ASSERT_EQ(RunCoverageSysCall(f, "$coverage_save", kToggle, kName), kOk);
  ASSERT_EQ(Cov(f).Control(CoverageControl::kReset, kToggle, "top.dut"),
            CoverageStatus::kOk);
  ASSERT_EQ(Cov(f).CoverageGet("top.dut", kToggle), kNoCov);
}

TEST(CoverageMerge, FoundButMissingTypeReportsNoCoverage) {
  SimFixture f;
  Cov(f).SetCoveredItems("top.dut", kToggle, 6);
  SaveTogglesThenClearThem(f);

  EXPECT_EQ(RunMerge(f, kAssertion, kName), kNoCov);
  EXPECT_EQ(Cov(f).CoverageGet("top.dut", kAssertion), kNoCov);
  EXPECT_EQ(Cov(f).CoverageGet("top.dut", kToggle), kNoCov);
}

TEST(CoverageMerge, UnknownNameReportsError) {
  SimFixture f;
  EXPECT_EQ(RunMerge(f, kToggle, "nonesuch.cov"), kError);
}

TEST(CoverageMerge, MissingArgumentsIsBadArgument) {
  SimFixture f;
  auto* call = MkSysCall(f.arena, "$coverage_merge", {});
  EXPECT_EQ(static_cast<int32_t>(EvalExpr(call, f.ctx, f.arena).ToUint64()),
            kError);
}

TEST(CoverageMerge, LoadsTheCoverageDataIntoTheSimulation) {
  SimFixture f;
  Cov(f).SetCoveredItems("top.dut", kToggle, 6);
  Cov(f).SetCoveredItems("top.dut.u1", kToggle, 4);
  SaveTogglesThenClearThem(f);

  EXPECT_EQ(RunMerge(f, kToggle, kName), kOk);

  EXPECT_EQ(Cov(f).CoverageGet("top.dut", kToggle, false), 6);
  EXPECT_EQ(Cov(f).CoverageGet("top.dut", kToggle), 10);
}

TEST(CoverageMerge, CombinesWithCoverageAlreadyCollected) {
  SimFixture f;
  Cov(f).SetCoveredItems("top.dut", kToggle, 4);
  Cov(f).SetCoveredItems("top.dut.u1", kToggle, 7);
  SaveTogglesThenClearThem(f);
  Cov(f).SetCoveredItems("top.dut", kToggle, 9);
  Cov(f).SetCoveredItems("top.dut.u1", kToggle, 1);

  EXPECT_EQ(RunMerge(f, kToggle, kName), kOk);

  EXPECT_EQ(Cov(f).CoverageGet("top.dut", kToggle, false), 9);
  EXPECT_EQ(Cov(f).CoverageGet("top.dut.u1", kToggle), 7);
}

TEST(CoverageMerge, AMissingNameIsAnError) {
  SimFixture f;
  auto* empty_name =
      MkSysCall(f.arena, "$coverage_merge", {MkInt(f.arena, kToggle), nullptr});
  auto* no_name =
      MkSysCall(f.arena, "$coverage_merge", {MkInt(f.arena, kToggle)});
  EXPECT_EQ(
      static_cast<int32_t>(EvalExpr(empty_name, f.ctx, f.arena).ToUint64()),
      kError);
  EXPECT_EQ(static_cast<int32_t>(EvalExpr(no_name, f.ctx, f.arena).ToUint64()),
            kError);
}

TEST(CoverageMerge, AStringVariableNamesTheDatabaseToMerge) {
  SimFixture f;
  const std::string kOut = RunCapture(
      "module mid;\n"
      "  logic [1:0] m = 0;\n"
      "endmodule\n"
      "module top;\n"
      "  mid dut();\n"
      "  string db;\n"
      "  int r1, r2, r3, r4;\n"
      "  initial begin\n"
      "    dut.m = 3;\n"
      "    #1 dut.m = 0;\n"
      "    #1 r1 = $coverage_save(23, \"lit.cov\");\n"
      "    r2 = $coverage_control(2, 23, 11, $root);\n"
      "    db = \"lit.cov\";\n"
      "    r3 = $coverage_merge(23, db);\n"
      "    r4 = $coverage_get(23, 10, dut);\n"
      "    db = {\"no\", \"such.cov\"};\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", r1, r2, r3, r4,\n"
      "             $coverage_merge(23, db),\n"
      "             $coverage_merge(21, $sformatf(\"%s\", \"lit.cov\")));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(kOut, "1 1 1 2 -1 0\n");
}

TEST(CoverageMerge, AFailedMergeUsedDirectlyIsNegative) {
  SimFixture f;
  const std::string kOut = RunCapture(
      "module top;\n"
      "  initial begin\n"
      "    $display(\"%0d %0d\", $coverage_merge(23, \"absent.cov\"),\n"
      "             $coverage_merge(23, \"absent.cov\") < 0);\n"
      "    if ($coverage_merge(23, \"absent.cov\") < 0) $display(\"below\");\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(kOut, "-1 1\nbelow\n");
}

}  // namespace
