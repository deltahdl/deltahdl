#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiVlogInfoSim : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  DiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
};

TEST_F(VpiVlogInfoSim, GetVlogInfoReturnsProductAndVersion) {
  s_vpi_vlog_info info = {};
  EXPECT_EQ(vpi_get_vlog_info(&info), 1);
  ASSERT_NE(info.product, nullptr);
  ASSERT_NE(info.version, nullptr);
  EXPECT_STREQ(info.product, "DeltaHDL");
  EXPECT_STREQ(info.version, "0.1.0");
  EXPECT_EQ(info.argc, 0);
}

TEST_F(VpiVlogInfoSim, GetVlogInfoReturnsZeroOnFailure) {
  EXPECT_EQ(vpi_get_vlog_info(nullptr), 0);
}

TEST_F(VpiVlogInfoSim, GetVlogInfoReportsInvocationCommandLine) {
  vpi_ctx_.SetInvocationArguments("delta-sim", {"-top", "dut", "+define+FOO"});

  s_vpi_vlog_info info = {};
  EXPECT_EQ(vpi_get_vlog_info(&info), 1);

  ASSERT_EQ(info.argc, 4);
  ASSERT_NE(info.argv, nullptr);

  EXPECT_STREQ(info.argv[0], "delta-sim");
  EXPECT_STREQ(info.argv[1], "-top");
  EXPECT_STREQ(info.argv[2], "dut");
  EXPECT_STREQ(info.argv[3], "+define+FOO");
}

TEST_F(VpiVlogInfoSim, GetVlogInfoReportsToolNameWhenNoOptions) {
  vpi_ctx_.SetInvocationArguments("delta-sim", {});

  s_vpi_vlog_info info = {};
  EXPECT_EQ(vpi_get_vlog_info(&info), 1);

  ASSERT_EQ(info.argc, 1);
  ASSERT_NE(info.argv, nullptr);
  EXPECT_STREQ(info.argv[0], "delta-sim");
}

TEST_F(VpiVlogInfoSim, TheVendorOptionWrittenLastNamesNoFile) {
  vpi_ctx_.SetInvocationArguments("deltahdl", {"-f"});

  s_vpi_vlog_info info = {};
  ASSERT_EQ(vpi_get_vlog_info(&info), 1);
  ASSERT_EQ(info.argc, 2);
  EXPECT_STREQ(info.argv[1], "-f");
}

}  // namespace
}  // namespace delta
