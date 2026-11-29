#include <gtest/gtest.h>

#include <string>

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

class VpiMcdNameSim : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  DiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;

  static constexpr PLI_UINT32 kMsbChannel = 0x80000000u;
};

TEST_F(VpiMcdNameSim, ReturnsNameOfFileNamedByDescriptor) {
  char name[] = "trace.log";
  PLI_UINT32 mcd = vpi_mcd_open(name);
  ASSERT_NE(mcd, 0u);

  PLI_BYTE8* reported = vpi_mcd_name(mcd);
  ASSERT_NE(reported, nullptr);
  EXPECT_STREQ(reported, "trace.log");
}

TEST_F(VpiMcdNameSim, ReportsNameOfFopenFileIncludingFdWithMsbSet) {
  PLI_UINT32 fd = kMsbChannel | 0x5u;
  vpi_ctx_.RegisterFopenMcdFile("from_fopen.log", fd);

  PLI_BYTE8* reported = vpi_mcd_name(fd);
  ASSERT_NE(reported, nullptr);
  EXPECT_STREQ(reported, "from_fopen.log");
}

TEST_F(VpiMcdNameSim, ReturnsNullOnError) {
  EXPECT_EQ(vpi_mcd_name(0u), nullptr);

  EXPECT_EQ(vpi_mcd_name(0x00000008u), nullptr);
}

TEST_F(VpiMcdNameSim, AFileClosedByVpiMcdCloseIsNamedNothing) {
  char name[] = "closed.log";
  const PLI_UINT32 kMcd = vpi_mcd_open(name);
  ASSERT_NE(kMcd, 0u);
  ASSERT_STREQ(vpi_mcd_name(kMcd), "closed.log");
  ASSERT_EQ(vpi_mcd_close(kMcd), 0u);
  EXPECT_EQ(vpi_mcd_name(kMcd), nullptr);
}

TEST_F(VpiMcdNameSim, OverwritesReturnedValueOnSubsequentCalls) {
  char a[] = "alpha.log";
  char b[] = "bravo.log";
  PLI_UINT32 mcd_a = vpi_mcd_open(a);
  PLI_UINT32 mcd_b = vpi_mcd_open(b);
  ASSERT_NE(mcd_a, 0u);
  ASSERT_NE(mcd_b, 0u);

  PLI_BYTE8* first = vpi_mcd_name(mcd_a);
  ASSERT_NE(first, nullptr);
  std::string retained(first);
  EXPECT_EQ(retained, "alpha.log");

  PLI_BYTE8* second = vpi_mcd_name(mcd_b);
  ASSERT_NE(second, nullptr);
  EXPECT_EQ(second, first);
  EXPECT_STREQ(first, "bravo.log");
  EXPECT_EQ(retained, "alpha.log");
}

TEST_F(VpiMcdNameSim, AMultiChannelDescriptorNamesNoOneFile) {
  char first[] = "first.log";
  char second[] = "second.log";
  PLI_UINT32 mcd_first = vpi_mcd_open(first);
  PLI_UINT32 mcd_second = vpi_mcd_open(second);
  ASSERT_NE(mcd_first, 0u);
  ASSERT_NE(mcd_second, 0u);
  ASSERT_STREQ(vpi_mcd_name(mcd_first), "first.log");
  ASSERT_STREQ(vpi_mcd_name(mcd_second), "second.log");

  EXPECT_EQ(vpi_mcd_name(mcd_first | mcd_second), nullptr);
}

}  // namespace
}  // namespace delta
