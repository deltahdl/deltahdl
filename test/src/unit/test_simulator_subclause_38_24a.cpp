#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiMcdCloseSim : public ::testing::Test {
 protected:
  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  GuardedDiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};

  static constexpr PLI_UINT32 kLsbChannel = 0x00000001u;
};

TEST_F(VpiMcdCloseSim, ClosesFileAndReturnsZeroOnSuccess) {
  char name[] = "trace.log";
  PLI_UINT32 mcd = vpi_mcd_open(name);
  ASSERT_NE(mcd, 0u);

  EXPECT_EQ(vpi_mcd_close(mcd), 0u);

  char again[] = "again.log";
  EXPECT_EQ(vpi_mcd_open(again), mcd);
}

TEST_F(VpiMcdCloseSim, ClosesSeveralChannelsSimultaneously) {
  char a[] = "a.txt";
  char b[] = "b.txt";
  PLI_UINT32 mcd_a = vpi_mcd_open(a);
  PLI_UINT32 mcd_b = vpi_mcd_open(b);
  ASSERT_NE(mcd_a, 0u);
  ASSERT_NE(mcd_b, 0u);

  EXPECT_EQ(vpi_mcd_close(mcd_a | mcd_b), 0u);
}

TEST_F(VpiMcdCloseSim, ReturnsUnclosedChannelsOnError) {
  char name[] = "open.log";
  PLI_UINT32 open_mcd = vpi_mcd_open(name);
  ASSERT_NE(open_mcd, 0u);

  PLI_UINT32 stale = (open_mcd == 0x40000000u) ? 0x20000000u : 0x40000000u;
  ASSERT_EQ(open_mcd & stale, 0u);

  EXPECT_EQ(vpi_mcd_close(open_mcd | stale), stale);
}

TEST_F(VpiMcdCloseSim, PredefinedDescriptorOneCannotBeClosed) {
  EXPECT_EQ(vpi_mcd_close(kLsbChannel), kLsbChannel);

  char name[] = "real.log";
  PLI_UINT32 mcd = vpi_mcd_open(name);
  ASSERT_NE(mcd, 0u);
  EXPECT_EQ(vpi_mcd_close(mcd | kLsbChannel), kLsbChannel);
}

TEST_F(VpiMcdCloseSim, ReportsAllUnclosedChannelsWhileClosingTheRest) {
  char name[] = "live.log";
  PLI_UINT32 live = vpi_mcd_open(name);
  ASSERT_NE(live, 0u);

  PLI_UINT32 stale = (live == 0x40000000u) ? 0x20000000u : 0x40000000u;
  ASSERT_EQ(live & stale, 0u);

  PLI_UINT32 result = vpi_mcd_close(live | stale | kLsbChannel);
  EXPECT_EQ(result, stale | kLsbChannel);
}

TEST_F(VpiMcdCloseSim, AnEmptyDescriptorLeavesNothingUnclosed) {
  EXPECT_EQ(vpi_mcd_close(0u), 0u);
}

TEST_F(VpiMcdCloseSim, AChannelAlreadyClosedIsReportedBack) {
  char name[] = "twice.log";
  PLI_UINT32 mcd = vpi_mcd_open(name);
  ASSERT_NE(mcd, 0u);
  ASSERT_EQ(vpi_mcd_close(mcd), 0u);

  EXPECT_EQ(vpi_mcd_close(mcd), mcd);
}

TEST_F(VpiMcdCloseSim, AnFdNamingNoOpenFileIsReportedBack) {
  PLI_UINT32 unknown_fd = 0x80000007u;

  EXPECT_EQ(vpi_mcd_close(unknown_fd), unknown_fd);
}

}  // namespace
}  // namespace delta
