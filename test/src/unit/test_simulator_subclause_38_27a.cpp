#include <gtest/gtest.h>

#include <string>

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

class VpiMcdOpenSim : public ::testing::Test {
 protected:
  static int ChannelCount(PLI_UINT32 mcd) {
    int n = 0;
    for (PLI_UINT32 m = mcd; m != 0; m &= m - 1) ++n;
    return n;
  }

  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  GuardedDiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};

  static constexpr PLI_UINT32 kLsbChannel = 0x00000001u;
  static constexpr PLI_UINT32 kMsbChannel = 0x80000000u;
};

TEST_F(VpiMcdOpenSim, OpensFileForWritingAndReturnsMcd) {
  char name[] = "trace.log";
  PLI_UINT32 mcd = vpi_mcd_open(name);

  EXPECT_NE(mcd, 0u);
}

TEST_F(VpiMcdOpenSim, FreshDescriptorsAvoidReservedLsbAndMsbChannels) {
  char a[] = "a.txt";
  char b[] = "b.txt";
  PLI_UINT32 mcd_a = vpi_mcd_open(a);
  PLI_UINT32 mcd_b = vpi_mcd_open(b);

  for (PLI_UINT32 mcd : {mcd_a, mcd_b}) {
    EXPECT_EQ(ChannelCount(mcd), 1);
    EXPECT_EQ(mcd & kLsbChannel, 0u);
    EXPECT_EQ(mcd & kMsbChannel, 0u);
  }
  EXPECT_NE(mcd_a, mcd_b);
}

TEST_F(VpiMcdOpenSim, ReturnsZeroOnError) {
  EXPECT_EQ(vpi_mcd_open(nullptr), 0u);
}

TEST_F(VpiMcdOpenSim, ReopeningSameFileReturnsExistingDescriptor) {
  char name[] = "shared.log";
  PLI_UINT32 first = vpi_mcd_open(name);
  ASSERT_NE(first, 0u);

  PLI_UINT32 second = vpi_mcd_open(name);
  EXPECT_EQ(second, first);

  char other[] = "other.log";
  PLI_UINT32 third = vpi_mcd_open(other);
  EXPECT_NE(third, first);
  EXPECT_EQ(ChannelCount(third), 1);
}

TEST_F(VpiMcdOpenSim, ExhaustedChannelsReturnZero) {
  PLI_UINT32 used = 0;
  for (int i = 0; i < 30; ++i) {
    std::string name = "file" + std::to_string(i) + ".log";
    PLI_UINT32 mcd = vpi_mcd_open(name.data());
    ASSERT_NE(mcd, 0u) << "channel " << i << " should have been available";
    EXPECT_EQ(used & mcd, 0u);
    used |= mcd;
  }

  char overflow[] = "overflow.log";
  EXPECT_EQ(vpi_mcd_open(overflow), 0u);
}

}  // namespace
}  // namespace delta
