#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_vpi_run.h"
#include "simulator/coverage_control.h"
#include "simulator/sim_context.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiCoverageControlSim : public ::testing::Test {
 protected:
  static int Status(CoverageStatus s) { return static_cast<int>(s); }

  static constexpr int kSvCovAssertion = 20;

  int Covered() {
    return vpi_ctx_.GetCoverageControlState().CoverageGet("top.dut",
                                                          kSvCovAssertion);
  }

  void SaveThreeAssertionsThenClearThem() {
    CoverageControlState& cov = vpi_ctx_.GetCoverageControlState();
    cov.SetAvailability("top.dut", kSvCovAssertion,
                        CoverageAvailability::kFull);
    cov.SetCoveredItems("top.dut", kSvCovAssertion, 3);
    ASSERT_EQ(vpi_control(vpiCoverageSave, vpiAssertCoverage, "covdb"),
              Status(CoverageStatus::kOk));
    cov.Control(CoverageControl::kReset, kSvCovAssertion, "top.dut");
    ASSERT_EQ(Covered(), Status(CoverageStatus::kNoCoverage));
  }

  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  GuardedDiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

TEST_F(VpiCoverageControlSim, SaveAppliesCoverageSaveRules) {
  SaveThreeAssertionsThenClearThem();
  EXPECT_EQ(vpi_control(vpiCoverageMerge, vpiAssertCoverage, "covdb"),
            Status(CoverageStatus::kOk));

  EXPECT_EQ(vpi_control(vpiCoverageSave, vpiToggleCoverage, "toggledb"),
            Status(CoverageStatus::kNoCoverage));
  EXPECT_EQ(vpi_control(vpiCoverageMerge, vpiToggleCoverage, "toggledb"),
            Status(CoverageStatus::kError));
}

TEST_F(VpiCoverageControlSim, MergeAppliesCoverageMergeRules) {
  SaveThreeAssertionsThenClearThem();

  EXPECT_EQ(vpi_control(vpiCoverageMerge, vpiAssertCoverage, "missing"),
            Status(CoverageStatus::kError));
  EXPECT_EQ(vpi_control(vpiCoverageMerge, vpiToggleCoverage, "covdb"),
            Status(CoverageStatus::kNoCoverage));
  EXPECT_EQ(Covered(), Status(CoverageStatus::kNoCoverage));

  EXPECT_EQ(vpi_control(vpiCoverageMerge, vpiAssertCoverage, "covdb"),
            Status(CoverageStatus::kOk));
  EXPECT_EQ(Covered(), 3);
}

constexpr const char* kCoverageScopes =
    "module dut;\n"
    "  logic clk = 0, a = 1;\n"
    "  chk: assert property (@(posedge clk) a);\n"
    "  initial #1 clk = 1;\n"
    "endmodule\n"
    "module quiet; logic s; endmodule\n"
    "module top; dut d(); quiet q(); endmodule\n";

class CoverageControlOfARun : public VpiDesignRun {
 protected:
  static int Status(CoverageStatus s) { return static_cast<int>(s); }

  CoverageControlState& Cov() { return f_.ctx.GetCoverageControlState(); }

  bool Collecting(int type) { return Cov().IsCollecting("top.d", type); }
};

TEST_F(CoverageControlOfARun, StartControlsCoverageOverTheInstanceHandle) {
  Run(kCoverageScopes);
  vpiHandle d = By("top.d");
  ASSERT_NE(d, nullptr);
  ASSERT_EQ(vpi_control(vpiCoverageStop, vpiAssertCoverage, d),
            Status(CoverageStatus::kOk));
  ASSERT_FALSE(Collecting(kCoverageTypeAssertion));
  const auto kStarts = Cov().StartCount("top.d", kCoverageTypeAssertion);

  EXPECT_EQ(vpi_control(vpiCoverageStart, vpiAssertCoverage, d),
            Status(CoverageStatus::kOk));
  EXPECT_TRUE(Collecting(kCoverageTypeAssertion));
  EXPECT_EQ(Cov().StartCount("top.d", kCoverageTypeAssertion), kStarts + 1);

  EXPECT_EQ(vpi_control(vpiCoverageStart, vpiAssertCoverage, d),
            Status(CoverageStatus::kOk));
  EXPECT_EQ(Cov().StartCount("top.d", kCoverageTypeAssertion), kStarts + 1);
}

TEST_F(CoverageControlOfARun, StopAndResetApplyTheControlRules) {
  Run(kCoverageScopes);
  vpiHandle d = By("top.d");
  ASSERT_NE(d, nullptr);
  ASSERT_TRUE(Collecting(kCoverageTypeAssertion));
  ASSERT_EQ(vpi_get(vpiAssertCoverage, d), 1);
  const auto kStops = Cov().StopCount("top.d", kCoverageTypeAssertion);
  const auto kResets = Cov().ResetCount("top.d", kCoverageTypeAssertion);

  EXPECT_EQ(vpi_control(vpiCoverageStop, vpiAssertCoverage, d),
            Status(CoverageStatus::kOk));
  EXPECT_FALSE(Collecting(kCoverageTypeAssertion));
  EXPECT_EQ(Cov().StopCount("top.d", kCoverageTypeAssertion), kStops + 1);

  EXPECT_EQ(vpi_control(vpiCoverageReset, vpiAssertCoverage, d),
            Status(CoverageStatus::kOk));
  EXPECT_EQ(Cov().ResetCount("top.d", kCoverageTypeAssertion), kResets + 1);
  EXPECT_EQ(vpi_get(vpiAssertCoverage, d), 0);
}

TEST_F(CoverageControlOfARun, CheckReportsAvailabilityWithoutChangingState) {
  Run(kCoverageScopes);
  vpiHandle d = By("top.d");
  vpiHandle q = By("top.q");
  ASSERT_NE(d, nullptr);
  ASSERT_NE(q, nullptr);
  ASSERT_EQ(vpi_control(vpiCoverageStop, vpiStatementCoverage, d),
            Status(CoverageStatus::kOk));

  EXPECT_EQ(vpi_control(vpiCoverageCheck, vpiStatementCoverage, d),
            Status(CoverageStatus::kOk));
  EXPECT_EQ(vpi_control(vpiCoverageCheck, vpiStatementCoverage, q),
            Status(CoverageStatus::kNoCoverage));
  EXPECT_FALSE(Collecting(kCoverageTypeStatement));
  EXPECT_FALSE(Cov().IsCollecting("top.q", kCoverageTypeStatement));
}

TEST_F(CoverageControlOfARun, ControlWithNoHandleIsAnError) {
  Run(kCoverageScopes);
  const auto kStarts = Cov().StartCount("top.d", kCoverageTypeAssertion);
  EXPECT_EQ(vpi_control(vpiCoverageStart, vpiAssertCoverage,
                        static_cast<vpiHandle>(nullptr)),
            Status(CoverageStatus::kError));
  EXPECT_EQ(Cov().StartCount("top.d", kCoverageTypeAssertion), kStarts);
}

TEST_F(CoverageControlOfARun, InstanceLevelControlActsOnTheNamedTypeAlone) {
  Run(kCoverageScopes);
  vpiHandle d = By("top.d");
  ASSERT_NE(d, nullptr);
  ASSERT_TRUE(Collecting(kCoverageTypeStatement));
  ASSERT_TRUE(Collecting(kCoverageTypeToggle));
  ASSERT_TRUE(Collecting(kCoverageTypeAssertion));
  const auto kStops = Cov().StopCount("top.d", kCoverageTypeStatement);

  EXPECT_EQ(vpi_control(vpiCoverageStop, vpiToggleCoverage, d),
            Status(CoverageStatus::kOk));
  EXPECT_FALSE(Collecting(kCoverageTypeToggle));
  EXPECT_TRUE(Collecting(kCoverageTypeStatement));
  EXPECT_TRUE(Collecting(kCoverageTypeAssertion));
  EXPECT_EQ(Cov().StopCount("top.d", kCoverageTypeStatement), kStops);
}

TEST_F(CoverageControlOfARun, TheHandleFormRefusesAnOperationNamingNoControl) {
  Run(kCoverageScopes);
  vpiHandle d = By("top.d");
  ASSERT_NE(d, nullptr);
  ASSERT_EQ(vpi_control(vpiCoverageStop, vpiAssertCoverage, d),
            Status(CoverageStatus::kOk));
  EXPECT_NE(vpi_control(vpiCoverageStart + 1000, vpiAssertCoverage, d),
            Status(CoverageStatus::kOk));
  EXPECT_FALSE(Collecting(kCoverageTypeAssertion));
}

TEST_F(CoverageControlOfARun, TheHandleFormActsOnNoCoverageOfAnUnknownType) {
  Run(kCoverageScopes);
  vpiHandle d = By("top.d");
  ASSERT_NE(d, nullptr);
  const std::vector<std::pair<int, int>> kArmed = {
      {vpiStatementCoverage, kCoverageTypeStatement},
      {vpiToggleCoverage, kCoverageTypeToggle},
      {vpiAssertCoverage, kCoverageTypeAssertion}};
  std::vector<std::uint64_t> starts;
  for (const auto& [kProperty, kType] : kArmed) {
    ASSERT_EQ(vpi_control(vpiCoverageStop, kProperty, d),
              Status(CoverageStatus::kOk));
    starts.push_back(Cov().StartCount("top.d", kType));
  }
  for (const int kUnknown : {vpiCovered, vpiCoveredCount}) {
    const int kResult = vpi_control(vpiCoverageStart, kUnknown, d);
    EXPECT_TRUE(kResult == Status(CoverageStatus::kError) ||
                kResult == Status(CoverageStatus::kNoCoverage))
        << kResult;
  }
  for (std::size_t i = 0; i < kArmed.size(); ++i) {
    EXPECT_FALSE(Collecting(kArmed[i].second)) << kArmed[i].second;
    EXPECT_EQ(Cov().StartCount("top.d", kArmed[i].second), starts[i])
        << kArmed[i].second;
  }
}

int g_stop_status = 0;

vpiHandle TopAssertion(std::string_view name) {
  vpiHandle it =
      vpi_iterate(vpiAssertion, vpi_handle_by_name(VpiText("top"), nullptr));
  while (vpiHandle obj = it == nullptr ? nullptr : vpi_scan(it)) {
    const char* own = vpi_get_str(vpiName, obj);
    if (own != nullptr && name == own) return obj;
  }
  return nullptr;
}

PLI_INT32 StopFirstCalltf(PLI_BYTE8*) {
  g_stop_status =
      vpi_control(vpiCoverageStop, vpiAssertCoverage, TopAssertion("first"));
  return 0;
}

bool RegisterStopFirst() {
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$stop_first");
  data.calltf = &StopFirstCalltf;
  return vpi_register_systf(&data) != nullptr;
}

using AssertionControlRun = VpiDesignRun;

TEST_F(AssertionControlRun, AnAssertionHandleControlsThatAssertionAlone) {
  ASSERT_TRUE(RegisterStopFirst());
  Run("module top;\n"
      "  logic clk = 0, a = 1;\n"
      "  first: assert property (@(posedge clk) a);\n"
      "  second: assert property (@(posedge clk) a);\n"
      "  initial begin\n"
      "    $stop_first;\n"
      "    #1 clk = 1; #1 clk = 0;\n"
      "  end\n"
      "endmodule\n");
  vpiHandle first = TopAssertion("first");
  vpiHandle second = TopAssertion("second");
  ASSERT_NE(first, nullptr);
  ASSERT_NE(second, nullptr);

  EXPECT_EQ(g_stop_status, static_cast<int>(CoverageStatus::kOk));
  EXPECT_EQ(vpi_get(vpiCovered, first), 0);
  EXPECT_EQ(vpi_get(vpiCovered, second), 1);
  EXPECT_EQ(
      vpi_get(vpiAssertCoverage, vpi_handle_by_name(VpiText("top"), nullptr)),
      1);
  EXPECT_EQ(vpi_control(vpiCoverageCheck, vpiAssertCoverage, first),
            static_cast<int>(CoverageStatus::kOk));
  EXPECT_EQ(vpi_control(vpiCoverageStart, vpiStatementCoverage, first),
            static_cast<int>(CoverageStatus::kError));

  EXPECT_EQ(vpi_control(vpiCoverageReset, vpiAssertCoverage, first),
            static_cast<int>(CoverageStatus::kOk));
  EXPECT_EQ(vpi_control(vpiCoverageReset, vpiAssertCoverage, second),
            static_cast<int>(CoverageStatus::kOk));
  EXPECT_EQ(vpi_get(vpiCovered, second), 0);
  EXPECT_EQ(vpi_get(vpiAssertSuccessCovered, second), 0);
  EXPECT_EQ(
      vpi_get(vpiAssertCoverage, vpi_handle_by_name(VpiText("top"), nullptr)),
      0);
}

TEST_F(AssertionControlRun, AnInstanceControlEndsAnAssertionsOwnStop) {
  ASSERT_TRUE(RegisterStopFirst());
  Run("module top;\n"
      "  logic clk = 0, a = 1;\n"
      "  int r;\n"
      "  first: assert property (@(posedge clk) a);\n"
      "  initial begin\n"
      "    $stop_first;\n"
      "    r = $coverage_control(1, 20, 10, \"top\");\n"
      "    r = $coverage_control(0, 20, 10, \"top\");\n"
      "    #1 clk = 1; #1 clk = 0;\n"
      "  end\n"
      "endmodule\n");
  vpiHandle first = TopAssertion("first");
  ASSERT_NE(first, nullptr);

  EXPECT_EQ(g_stop_status, static_cast<int>(CoverageStatus::kOk));
  EXPECT_EQ(vpi_get(vpiCovered, first), 1);
  EXPECT_EQ(vpi_control(vpiCoverageStart, vpiAssertCoverage, first),
            static_cast<int>(CoverageStatus::kOk));
}

constexpr const char* kItemControlDesign =
    "module top;\n"
    "  parameter [1:0] /* tool enum fsm_e */ IDLE = 0, RUN = 1;\n"
    "  /* tool state_vector st enum fsm_e */\n"
    "  logic [1:0] st;\n"
    "  int x;\n"
    "  initial begin\n"
    "    x = 1; st = IDLE; #1 st = RUN;\n"
    "  end\n"
    "endmodule\n";

constexpr int kItemControls[] = {vpiCoverageStart, vpiCoverageStop,
                                 vpiCoverageReset, vpiCoverageCheck};

TEST_F(AssertionControlRun, AStatementHandleIsRefusedStatementCoverageControl) {
  Run(kItemControlDesign);
  vpiHandle top = vpi_handle_by_name(VpiText("top"), nullptr);
  const int kBefore = vpi_get(vpiStatementCoverage, top);
  ASSERT_GT(kBefore, 0);
  const std::vector<vpiHandle> kProcs = ObjectsOf(vpiProcess, top);
  ASSERT_EQ(kProcs.size(), 1u);
  vpiHandle block = vpi_handle(vpiStmt, kProcs.front());
  ASSERT_NE(block, nullptr);
  vpiHandle first = ObjectsOf(vpiStmt, block).front();
  for (vpiHandle stmt : {block, first}) {
    for (const int kControl : kItemControls) {
      EXPECT_EQ(vpi_control(kControl, vpiStatementCoverage, stmt),
                static_cast<int>(CoverageStatus::kError))
          << kControl;
    }
  }
  EXPECT_EQ(vpi_get(vpiStatementCoverage, top), kBefore);
}

TEST_F(AssertionControlRun, AnFsmHandleIsRefusedFsmStateCoverageControl) {
  Run(kItemControlDesign);
  vpiHandle top = vpi_handle_by_name(VpiText("top"), nullptr);
  const int kBefore = vpi_get(vpiFsmStateCoverage, top);
  ASSERT_GT(kBefore, 0);
  vpiHandle fsm = Named(vpiFsm, top, "st");
  ASSERT_NE(fsm, nullptr);
  vpiHandle st = vpi_handle_by_name(VpiText("top.st"), nullptr);
  ASSERT_NE(st, nullptr);
  for (vpiHandle item : {fsm, st}) {
    for (const int kControl : kItemControls) {
      EXPECT_EQ(vpi_control(kControl, vpiFsmStateCoverage, item),
                static_cast<int>(CoverageStatus::kError))
          << kControl;
    }
  }
  EXPECT_EQ(vpi_get(vpiFsmStateCoverage, top), kBefore);
}

TEST_F(AssertionControlRun, ASignalHandleIsRefusedToggleCoverageControl) {
  Run("module top;\n"
      "  logic [3:0] v;\n"
      "  wire [3:0] w = v;\n"
      "  initial begin\n"
      "    v = 4'b0000; #1 v = 4'b0011; #1 v = 4'b0001;\n"
      "  end\n"
      "endmodule\n");
  vpiHandle top = By("top");
  const int kBefore = vpi_get(vpiToggleCoverage, top);
  ASSERT_GT(kBefore, 0);
  for (const char* name : {"top.v", "top.w"}) {
    vpiHandle signal = By(name);
    ASSERT_NE(signal, nullptr) << name;
    for (const int kControl : kItemControls) {
      EXPECT_EQ(vpi_control(kControl, vpiToggleCoverage, signal),
                static_cast<int>(CoverageStatus::kError))
          << name << " " << kControl;
    }
  }
  EXPECT_EQ(vpi_get(vpiToggleCoverage, top), kBefore);
}

}  // namespace
}  // namespace delta
