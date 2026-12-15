#include <gtest/gtest.h>

#include <fstream>
#include <ios>
#include <iostream>
#include <iterator>
#include <streambuf>
#include <string>

#include "fixture_vpi_run.h"
#include "helpers_captured_output.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

std::string log_path;
std::string log_seen_after_flush;
PLI_INT32 flush_result = -1;

std::string ContentsOf(const std::string& path) {
  std::ifstream in(path, std::ios::binary);
  return {std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()};
}

PLI_INT32 PrintThenFlushCalltf(PLI_BYTE8*) {
  vpi_printf(VpiText("flushed text\n"));
  flush_result = vpi_flush();
  log_seen_after_flush = ContentsOf(log_path);
  return 0;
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

class FlushOfARun : public VpiDesignRun {
 protected:
  std::string StdoutOfAFlushingRun() {
    log_path = testing::TempDir() + "vpi_flush_run.log";
    log_seen_after_flush.clear();
    flush_result = -1;
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$probe");
    data.calltf = &PrintThenFlushCalltf;
    EXPECT_NE(vpi_register_systf(&data), nullptr);
    vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
    CaptureStdout();
    Run("module top; initial begin\n"
        "  $log(\"" +
        log_path +
        "\");\n"
        "  $display(\"before\"); $probe; $display(\"after\");\n"
        "end endmodule\n");
    vpi_.ConnectOutputChannel(nullptr);
    return GetCapturedStdout();
  }
};

TEST_F(FlushOfARun, FlushedTextReachesTheOutputChannel) {
  EXPECT_EQ(StdoutOfAFlushingRun(), "before\nflushed text\nafter\n");
  EXPECT_EQ(flush_result, 0);
}

TEST_F(FlushOfARun, FlushedTextIsInTheCurrentLogFileWhenTheFlushReturns) {
  StdoutOfAFlushingRun();
  EXPECT_EQ(flush_result, 0);
  EXPECT_EQ(log_seen_after_flush, "before\nflushed text\n");
}

TEST_F(FlushOfARun, AFlushTheOutputChannelRefusesReturnsNonzero) {
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$flush_around_a_refusal");
  data.calltf = &FlushAroundARefusalCalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
  vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
  CaptureStdout();
  Run("module top; initial $flush_around_a_refusal; endmodule\n");
  vpi_.ConnectOutputChannel(nullptr);
  EXPECT_EQ(GetCapturedStdout(), "before\n");
  EXPECT_EQ(flush_before_the_refusal, 0);
  EXPECT_NE(flush_during_the_refusal, 0);
  EXPECT_NE(channel_one_flush_during_the_refusal, 0);
}

}  // namespace
}  // namespace delta
