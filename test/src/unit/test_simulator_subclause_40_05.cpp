#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "helpers_coverage_syscall.h"
#include "simulator/coverage_control.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

constexpr int kSvCovAssertion = 20;
constexpr int kSvCovToggle = 23;

constexpr int kOk = static_cast<int>(CoverageStatus::kOk);
constexpr int kNoCov = static_cast<int>(CoverageStatus::kNoCoverage);

class VpiCoverageExtensions : public ::testing::Test {
 protected:
  void SetUp() override {
    vpi_ctx_.Attach(f_.ctx);
    SetGlobalVpiContext(&vpi_ctx_);
  }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  CoverageControlState& Cov() { return f_.ctx.GetCoverageControlState(); }

  SimFixture f_;
  VpiContext vpi_ctx_;
};

TEST_F(VpiCoverageExtensions, WhatTheSystemFunctionSavedTheVpiMergeLoads) {
  Cov().SetAvailability("top.dut", kSvCovAssertion,
                        CoverageAvailability::kFull);
  ASSERT_EQ(
      RunCoverageSysCall(f_, "$coverage_save", kSvCovAssertion, "run.cov"),
      kOk);

  EXPECT_EQ(vpi_control(vpiCoverageMerge, vpiAssertCoverage, "run.cov"), kOk);
  EXPECT_EQ(Cov().MergeCount("run.cov"), 1u);
}

TEST_F(VpiCoverageExtensions, WhatTheVpiSaveWroteTheSystemFunctionMerges) {
  Cov().SetAvailability("top.dut", kSvCovToggle, CoverageAvailability::kFull);
  ASSERT_EQ(vpi_control(vpiCoverageSave, vpiToggleCoverage, "vpi.cov"), kOk);

  EXPECT_EQ(RunMerge(f_, kSvCovToggle, "vpi.cov"), kOk);
  EXPECT_EQ(Cov().MergeCount("vpi.cov"), 1u);
}

TEST_F(VpiCoverageExtensions, AVpiSaveOfATypeWithNoCoverageStillSavesNothing) {
  Cov().SetAvailability("top.dut", kSvCovToggle, CoverageAvailability::kFull);

  EXPECT_EQ(vpi_control(vpiCoverageSave, vpiStatementCoverage, "vpi.cov"),
            kNoCov);
  EXPECT_EQ(Cov().SaveCount("vpi.cov"), 0u);
}

int g_reset_status = -2;
int g_query_after_reset = -2;

PLI_INT32 ResetStatementsOfDCalltf(PLI_BYTE8*) {
  vpiHandle d = vpi_handle_by_name(VpiText("top.d"), nullptr);
  g_reset_status = vpi_control(vpiCoverageReset, vpiStatementCoverage, d);
  g_query_after_reset = vpi_get(vpiStatementCoverage, d);
  return 0;
}

class CoverageExtensionsOfARun : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    g_reset_status = -2;
    g_query_after_reset = -2;
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$reset_d_statements");
    data.calltf = &ResetStatementsOfDCalltf;
    ASSERT_NE(vpi_register_systf(&data), nullptr);
  }
};

TEST_F(CoverageExtensionsOfARun,
       TheVpiQueryReportsTheCoverageTheLanguageReports) {
  Run("module dut; int x, y; initial begin x = 1; #1 y = 2; end endmodule\n"
      "module top; dut d(); int got;\n"
      "  initial #2 got = $coverage_get(22, 11, \"top.d\");\n"
      "endmodule\n");
  const int kQueried = vpi_get(vpiStatementCoverage, By("top.d"));
  EXPECT_GT(kQueried, 0);
  EXPECT_EQ(kQueried, IntegerOf(By("top.got")));
}

TEST_F(CoverageExtensionsOfARun, TheVpiControlResetsWhatTheVpiQueryReports) {
  Run("module dut; int x; initial x = 1; endmodule\n"
      "module top; dut d(); int before, after;\n"
      "  initial begin\n"
      "    #1 before = $coverage_get(22, 11, \"top.d\");\n"
      "    $reset_d_statements;\n"
      "    after = $coverage_get(22, 11, \"top.d\");\n"
      "  end\n"
      "endmodule\n");
  ASSERT_GT(IntegerOf(By("top.before")), 0);
  EXPECT_EQ(g_reset_status, kOk);
  EXPECT_EQ(g_query_after_reset, kNoCov);
  EXPECT_EQ(IntegerOf(By("top.after")), kNoCov);
  EXPECT_EQ(vpi_get(vpiStatementCoverage, By("top.d")), kNoCov);
}

}  // namespace
}  // namespace delta
