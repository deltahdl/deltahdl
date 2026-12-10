#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "builders_systask.h"
#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "simulator/coverage_control.h"
#include "simulator/evaluation.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_user.h"

using namespace delta;

namespace {

constexpr int kAssertion = 20;
constexpr int kFsmState = 21;
constexpr int kStatement = 22;
constexpr int kToggle = 23;
constexpr int kHier = 11;
constexpr int kStart = 0;

constexpr std::string_view kScope = "top.dut";

int RunControl(SimFixture& f, int control, int coverage_type,
               std::string_view scope) {
  auto* call = MkSysCall(
      f.arena, "$coverage_control",
      {MkInt(f.arena, static_cast<uint64_t>(control)),
       MkInt(f.arena, static_cast<uint64_t>(coverage_type)),
       MkInt(f.arena, static_cast<uint64_t>(kHier)), MkStr(f.arena, scope)});
  return static_cast<int32_t>(EvalExpr(call, f.ctx, f.arena).ToUint64());
}

int RunGet(SimFixture& f, int coverage_type, std::string_view scope) {
  auto* call = MkSysCall(
      f.arena, "$coverage_get",
      {MkInt(f.arena, static_cast<uint64_t>(coverage_type)),
       MkInt(f.arena, static_cast<uint64_t>(kHier)), MkStr(f.arena, scope)});
  return static_cast<int32_t>(EvalExpr(call, f.ctx, f.arena).ToUint64());
}

int RunGetMax(SimFixture& f, int coverage_type, std::string_view scope) {
  auto* call = MkSysCall(
      f.arena, "$coverage_get_max",
      {MkInt(f.arena, static_cast<uint64_t>(coverage_type)),
       MkInt(f.arena, static_cast<uint64_t>(kHier)), MkStr(f.arena, scope)});
  return static_cast<int32_t>(EvalExpr(call, f.ctx, f.arena).ToUint64());
}

TEST(CoverageApiCriteria, OneInterfaceServesEveryCoverageType) {
  SimFixture f;
  CoverageControlState& cov = f.ctx.GetCoverageControlState();
  cov.SetAvailability(std::string(kScope), kStatement,
                      CoverageAvailability::kFull);
  cov.SetAvailability(std::string(kScope), kToggle,
                      CoverageAvailability::kFull);
  cov.SetCoverableItems(std::string(kScope), kStatement, 40);
  cov.SetCoveredItems(std::string(kScope), kStatement, 10);
  cov.SetCoverableItems(std::string(kScope), kToggle, 8);
  cov.SetCoveredItems(std::string(kScope), kToggle, 2);

  EXPECT_EQ(RunControl(f, kStart, kStatement, kScope),
            static_cast<int>(CoverageStatus::kOk));
  EXPECT_EQ(RunControl(f, kStart, kToggle, kScope),
            static_cast<int>(CoverageStatus::kOk));
  EXPECT_EQ(RunGetMax(f, kStatement, kScope), 40);
  EXPECT_EQ(RunGetMax(f, kToggle, kScope), 8);
  EXPECT_EQ(RunGet(f, kStatement, kScope), 10);
  EXPECT_EQ(RunGet(f, kToggle, kScope), 2);
}

TEST(CoverageApiCriteria, TheMinimumCoverageTypesAreEachSupported) {
  SimFixture f;
  CoverageControlState& cov = f.ctx.GetCoverageControlState();
  cov.SetCoveredItems(std::string(kScope), kAssertion, 1);
  cov.SetCoveredItems(std::string(kScope), kFsmState, 2);
  cov.SetCoveredItems(std::string(kScope), kStatement, 3);
  cov.SetCoveredItems(std::string(kScope), kToggle, 4);

  EXPECT_EQ(RunGet(f, kAssertion, kScope), 1);
  EXPECT_EQ(RunGet(f, kFsmState, kScope), 2);
  EXPECT_EQ(RunGet(f, kStatement, kScope), 3);
  EXPECT_EQ(RunGet(f, kToggle, kScope), 4);
}

using CoverageTypesOfARun = VpiDesignRun;

TEST_F(CoverageTypesOfARun, TheVpiSideNamesTheSameMinimumTypes) {
  Run("module top;\n"
      "  parameter [1:0] /* tool enum fsm_e */ IDLE = 0, RUN = 1;\n"
      "  /* tool state_vector st enum fsm_e */\n"
      "  logic [1:0] st;\n"
      "  logic clk = 0, a = 1;\n"
      "  chk: assert property (@(posedge clk) a);\n"
      "  initial begin st = IDLE; #1 clk = 1; st = RUN; end\n"
      "endmodule\n");
  vpiHandle top = By("top");
  ASSERT_NE(top, nullptr);
  const std::vector<std::pair<int, int>> kTypes = {
      {vpiAssertCoverage, kAssertion},
      {vpiFsmStateCoverage, kFsmState},
      {vpiStatementCoverage, kStatement},
      {vpiToggleCoverage, kToggle}};
  CoverageControlState& cov = f_.ctx.GetCoverageControlState();
  for (const auto& [kProperty, kType] : kTypes) {
    ASSERT_EQ(vpi_control(vpiCoverageStop, kProperty, top),
              static_cast<int>(CoverageStatus::kOk))
        << "coverage type " << kProperty;
    ASSERT_FALSE(cov.IsCollecting("top", kType))
        << "coverage type " << kProperty;
    EXPECT_EQ(vpi_control(vpiCoverageStart, kProperty, top),
              static_cast<int>(CoverageStatus::kOk))
        << "coverage type " << kProperty;
    EXPECT_TRUE(cov.IsCollecting("top", kType))
        << "coverage type " << kProperty;
  }
}

TEST(CoverageApiCriteria, AnUnknownCoverageTypeBreaksNoExistingUsage) {
  SimFixture f;
  CoverageControlState& cov = f.ctx.GetCoverageControlState();
  cov.SetAvailability(std::string(kScope), kToggle,
                      CoverageAvailability::kFull);
  cov.SetCoveredItems(std::string(kScope), kToggle, 5);
  constexpr int kVendorCoverageType = 99;

  ASSERT_EQ(RunGet(f, kToggle, kScope), 5);
  EXPECT_EQ(RunGet(f, kVendorCoverageType, kScope),
            static_cast<int>(CoverageStatus::kNoCoverage));
  EXPECT_EQ(RunControl(f, kStart, kVendorCoverageType, kScope),
            static_cast<int>(CoverageStatus::kNoCoverage));

  EXPECT_EQ(RunGet(f, kToggle, kScope), 5);
}

TEST(CoverageApiCriteria, ASubhierarchyIsNamedRatherThanEnumerated) {
  SimFixture f;
  CoverageControlState& cov = f.ctx.GetCoverageControlState();
  cov.SetCoveredItems("top.dut", kStatement, 30);
  cov.SetCoveredItems("top.checker", kStatement, 4);

  EXPECT_EQ(RunGet(f, kStatement, "top.dut"), 30);
  EXPECT_EQ(RunGet(f, kStatement, "top.checker"), 4);

  EXPECT_EQ(RunGet(f, kStatement, "top.absent"),
            static_cast<int>(CoverageStatus::kError));
}

}  // namespace
