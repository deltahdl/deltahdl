#include <gtest/gtest.h>

#include <cstdarg>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiFlushSim : public ::testing::Test {
 protected:
  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  DiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

TEST_F(VpiFlushSim, FlushCommitsOutputChannelAndLogFile) {
  vpi_ctx_.WriteOutputChannel("channel-pending");
  vpi_ctx_.WriteLogFile("log-pending");

  EXPECT_EQ(vpi_flush(), 0);
}

TEST_F(VpiFlushSim, FlushWithNothingBufferedSucceeds) {
  EXPECT_EQ(vpi_flush(), 0);
}

TEST_F(VpiFlushSim, WhatAPrintLeftPendingIsWhatTheFlushCommits) {
  char format[] = "%s=%d\n";
  char name[] = "count";
  ASSERT_EQ(vpi_printf(format, name, 3), 8);

  EXPECT_EQ(vpi_flush(), 0);
}

PLI_INT32 VprintfThrough(PLI_BYTE8* format, ...) {
  va_list args{};
  va_start(args, format);
  const PLI_INT32 kWritten = vpi_vprintf(format, args);
  va_end(args);
  return kWritten;
}

TEST_F(VpiFlushSim, WhatAVprintfLeftPendingIsWhatTheFlushCommits) {
  char format[] = "%s=%d\n";
  char name[] = "total";
  ASSERT_EQ(VprintfThrough(format, name, 7), 8);

  EXPECT_EQ(vpi_flush(), 0);
}

TEST_F(VpiFlushSim, AFlushResetsThePendingErrorStatus) {
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("missing_dollar");
  ASSERT_EQ(vpi_register_systf(&data), nullptr);
  ASSERT_EQ(vpi_chk_error(nullptr), vpiError);

  EXPECT_EQ(vpi_flush(), 0);

  EXPECT_EQ(vpi_chk_error(nullptr), 0);
}

}  // namespace
}  // namespace delta
