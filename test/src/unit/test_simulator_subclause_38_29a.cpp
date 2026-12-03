#include <gtest/gtest.h>

#include <cstdarg>
#include <cstdio>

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

PLI_INT32 CallWithStartedVarargs(PLI_UINT32 mcd, const char* format, ...) {
  va_list ap{};
  va_start(ap, format);
  PLI_INT32 written = vpi_mcd_vprintf(mcd, const_cast<PLI_BYTE8*>(format), ap);
  va_end(ap);
  return written;
}

class VpiMcdVprintfSim : public ::testing::Test {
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

TEST_F(VpiMcdVprintfSim, ChannelOneReachesTheOutputChannelAndTheLog) {
  EXPECT_EQ(CallWithStartedVarargs(1u, "one %d\n", 1), 6);
  EXPECT_EQ(vpi_ctx_.OutputChannelBuffer(), "one 1\n");
  EXPECT_EQ(vpi_ctx_.LogFileBuffer(), "one 1\n");
}

TEST_F(VpiMcdVprintfSim, AMissingFormatReturnsEof) {
  EXPECT_EQ(CallWithStartedVarargs(PLI_UINT32{1} << 20, nullptr), EOF);
}

}  // namespace
}  // namespace delta
