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

class VpiMcdFlushSim : public ::testing::Test {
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

TEST_F(VpiMcdFlushSim, FlushingChannelOneCommitsTheToolsOutputChannelAndLog) {
  char format[] = "through-channel-one\n";
  ASSERT_EQ(vpi_mcd_printf(1, format), 20);
  ASSERT_EQ(vpi_ctx_.OutputChannelBuffer(), "through-channel-one\n");
  ASSERT_EQ(vpi_ctx_.LogFileBuffer(), "through-channel-one\n");

  EXPECT_EQ(vpi_mcd_flush(1), 0);

  EXPECT_TRUE(vpi_ctx_.OutputChannelBuffer().empty());
  EXPECT_TRUE(vpi_ctx_.LogFileBuffer().empty());
  EXPECT_EQ(vpi_ctx_.OutputChannelFlushed(), "through-channel-one\n");
  EXPECT_EQ(vpi_ctx_.LogFileFlushed(), "through-channel-one\n");
}

TEST_F(VpiMcdFlushSim, AToolFlushFailureIsReportedForChannelOne) {
  char format[] = "pending\n";
  ASSERT_EQ(vpi_mcd_printf(1, format), 8);
  vpi_ctx_.SetFlushShouldFail(true);

  EXPECT_NE(vpi_mcd_flush(1), 0);
  EXPECT_EQ(vpi_ctx_.OutputChannelBuffer(), "pending\n");
}

}  // namespace
}  // namespace delta
