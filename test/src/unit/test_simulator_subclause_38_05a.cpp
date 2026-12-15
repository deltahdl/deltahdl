#include <gtest/gtest.h>

#include <cstdarg>
#include <iostream>
#include <streambuf>
#include <string>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_vpi_run.h"
#include "helpers_captured_output.h"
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

class BufferRefusingTheFlush : public std::streambuf {
 protected:
  int_type overflow(int_type ch) override { return traits_type::not_eof(ch); }
  std::streamsize xsputn(const char*, std::streamsize n) override { return n; }
  int sync() override { return -1; }
};

PLI_INT32 flush_before_the_refusal = -1;
PLI_INT32 flush_during_the_refusal = -1;
PLI_INT32 channel_one_flush_during_the_refusal = -1;

PLI_INT32 FlushAroundARefusalCalltf(PLI_BYTE8*) {
  vpi_printf(VpiText("before\n"));
  flush_before_the_refusal = vpi_flush();
  BufferRefusingTheFlush refusing;
  std::streambuf* const kKept = std::cout.rdbuf(&refusing);
  vpi_printf(VpiText("during\n"));
  flush_during_the_refusal = vpi_flush();
  channel_one_flush_during_the_refusal = vpi_mcd_flush(1);
  std::cout.rdbuf(kKept);
  std::cout.clear();
  return 0;
}

PLI_INT32 nothing_pending_flush = -1;

PLI_INT32 FlushWithNothingPendingCalltf(PLI_BYTE8*) {
  nothing_pending_flush = vpi_flush();
  return 0;
}

class FlushInARun : public VpiDesignRun {
 protected:
  std::string StdoutOfARunCalling(PLI_INT32 (*calltf)(PLI_BYTE8*)) {
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$under_test");
    data.calltf = calltf;
    EXPECT_NE(vpi_register_systf(&data), nullptr);
    vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
    CaptureStdout();
    Run("module top; initial $under_test; endmodule\n");
    vpi_.ConnectOutputChannel(nullptr);
    return GetCapturedStdout();
  }
};

TEST_F(FlushInARun, AFlushTheOutputChannelRefusesReturnsNonzero) {
  EXPECT_EQ(StdoutOfARunCalling(&FlushAroundARefusalCalltf), "before\n");
  EXPECT_EQ(flush_before_the_refusal, 0);
  EXPECT_NE(flush_during_the_refusal, 0);
  EXPECT_NE(channel_one_flush_during_the_refusal, 0);
}

TEST_F(FlushInARun, AFlushWithNothingPendingReturnsZero) {
  nothing_pending_flush = -1;
  EXPECT_EQ(StdoutOfARunCalling(&FlushWithNothingPendingCalltf), "");
  EXPECT_EQ(nothing_pending_flush, 0);
}

}  // namespace
}  // namespace delta
