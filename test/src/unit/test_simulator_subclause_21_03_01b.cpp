#include <gtest/gtest.h>

#include <cstddef>
#include <cstdio>
#include <string>

#include "fixture_memory_files.h"
#include "fixture_simulator.h"
#include "helpers_captured_output.h"

using namespace delta;

namespace {

TEST(OpeningAndClosingFiles, NoOutputReachesStdoutAfterItIsClosed) {
  SimFixture f;
  CaptureStdout();
  RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    $fclose(32'h8000_0001);\n"
      "    $fdisplay(32'h8000_0001, \"after close\");\n"
      "  end\n"
      "endmodule\n",
      f);
  std::fflush(stdout);
  std::string written = GetCapturedStdout();
  EXPECT_EQ(written.find("after close"), std::string::npos) << written;
}

TEST(OpeningAndClosingFiles, NoOutputReachesStderrAfterItIsClosed) {
  SimFixture f;
  CaptureStderr();
  RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    $fclose(32'h8000_0002);\n"
      "    $fdisplay(32'h8000_0002, \"after close\");\n"
      "  end\n"
      "endmodule\n",
      f);
  std::fflush(stderr);
  std::string written = GetCapturedStderr();
  EXPECT_EQ(written.find("after close"), std::string::npos) << written;
}

TEST(OpeningAndClosingFiles,
     OutputThroughTheStderrDescriptorReachesStandardError) {
  SimFixture f;
  CaptureStderr();
  CaptureStdout();
  RunCapture(
      "module t;\n"
      "  initial $fdisplay(32'h8000_0002, \"to standard error\");\n"
      "endmodule\n",
      f);
  std::fflush(stdout);
  std::fflush(stderr);
  std::string to_out = GetCapturedStdout();
  std::string to_err = GetCapturedStderr();
  EXPECT_NE(to_err.find("to standard error"), std::string::npos) << to_err;
  EXPECT_EQ(to_out.find("to standard error"), std::string::npos) << to_out;
}

TEST(OpeningAndClosingFiles, AReadThroughTheStderrDescriptorIsRefused) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  integer c;\n"
                       "  initial begin\n"
                       "    c = $fgetc(32'h8000_0002);\n"
                       "    $display(\"%0d\", c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "-1\n");
}

TEST(OpeningAndClosingFiles, NoInputComesFromADescriptorAfterItIsClosed) {
  EXPECT_EQ(RunReading("QR", "  integer before, after;\n",
                       "    before = $fgetc(fd);\n"
                       "    $fclose(fd);\n"
                       "    after = $fgetc(fd);\n"
                       "    $display(\"%0d %0d\", before, after);\n"),
            "81 -1\n");
}

TEST(OpeningAndClosingFiles, AnMcdOpenWithEveryChannelInUseReturnsZero) {
  MemoryFiles files;
  for (std::size_t bit = 1; bit < 31; ++bit) files.WritesChannel(bit);
  EXPECT_EQ(RunCapture("module t;\n"
                       "  integer m = 7;\n"
                       "  initial begin\n"
                       "    m = $fopen(\"never_opened.txt\");\n"
                       "    $display(\"%0d\", m);\n"
                       "  end\n"
                       "endmodule\n",
                       files.f),
            "0\n");
}

TEST(OpeningAndClosingFiles, AnOpenThatFailsReturnsZeroAndFerrorTellsWhy) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string how = \"q\", why;\n"
                       "  integer fd = 7, code;\n"
                       "  initial begin\n"
                       "    fd = $fopen(\"never_opened.txt\", how);\n"
                       "    code = $ferror(fd, why);\n"
                       "    $display(\"%0d %0d %0d\", fd, code != 0, "
                       "why.len() > 0);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 1 1\n");
}

TEST(OpeningAndClosingFiles, ACloseOfADescriptorNotOpenLeavesTheOthersOpen) {
  MemoryFiles files;
  const PipedText& by_fd = files.Writes(0x80000003);
  const PipedText& by_channel = files.WritesChannel(1);
  RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    $fclose(32'h8000_0009);\n"
      "    $fclose(32'd4);\n"
      "    $fdisplay(32'h8000_0003, \"fd\");\n"
      "    $fdisplay(32'd2, \"channel\");\n"
      "    $fclose(32'h8000_0003);\n"
      "    $fclose(32'd2);\n"
      "  end\n"
      "endmodule\n",
      files.f);
  EXPECT_EQ(by_fd.Arrived(), "fd\n");
  EXPECT_EQ(by_channel.Arrived(), "channel\n");
}

TEST(OpeningAndClosingFiles, ACloseCancelsTheMonitorOnItsFileDescriptorAlone) {
  MemoryFiles files;
  const PipedText& closed = files.Writes(0x80000003);
  const PipedText& kept = files.Writes(0x80000004);
  RunCapture(
      "module t;\n"
      "  integer v = 0;\n"
      "  initial begin\n"
      "    $fmonitor(32'h8000_0003, \"closed %0d\", v);\n"
      "    $fmonitor(32'h8000_0004, \"kept %0d\", v);\n"
      "    #1 $fclose(32'h8000_0003);\n"
      "    v = 1;\n"
      "    #1 $fclose(32'h8000_0004);\n"
      "  end\n"
      "endmodule\n",
      files.f);
  EXPECT_EQ(closed.Arrived(), "closed 0\n");
  EXPECT_EQ(kept.Arrived(), "kept 0\nkept 1\n");
}

TEST(OpeningAndClosingFiles, ACloseCancelsTheMonitorOnItsChannelAlone) {
  MemoryFiles files;
  const PipedText& closed = files.WritesChannel(1);
  const PipedText& kept = files.WritesChannel(2);
  const PipedText& by_fd = files.Writes(0x80000003);
  RunCapture(
      "module t;\n"
      "  integer v = 0;\n"
      "  initial begin\n"
      "    $fmonitor(32'd2, \"closed %0d\", v);\n"
      "    $fmonitor(32'd4, \"kept %0d\", v);\n"
      "    $fmonitor(32'h8000_0003, \"fd %0d\", v);\n"
      "    #1 $fclose(32'd2);\n"
      "    v = 1;\n"
      "    #1 $fclose(32'd4);\n"
      "    $fclose(32'h8000_0003);\n"
      "  end\n"
      "endmodule\n",
      files.f);
  EXPECT_EQ(closed.Arrived(), "closed 0\n");
  EXPECT_EQ(kept.Arrived(), "kept 0\nkept 1\n");
  EXPECT_EQ(by_fd.Arrived(), "fd 0\nfd 1\n");
}

TEST(OpeningAndClosingFiles, ACloseCancelsTheStrobeOnItsDescriptorAlone) {
  MemoryFiles files;
  const PipedText& closed = files.Writes(0x80000003);
  const PipedText& kept = files.Writes(0x80000004);
  RunCapture(
      "module t;\n"
      "  integer v = 0;\n"
      "  initial begin\n"
      "    $fstrobe(32'h8000_0003, \"closed %0d\", v);\n"
      "    $fstrobe(32'h8000_0004, \"kept %0d\", v);\n"
      "    v = 5;\n"
      "    $fclose(32'h8000_0003);\n"
      "    #1 $fclose(32'h8000_0004);\n"
      "  end\n"
      "endmodule\n",
      files.f);
  EXPECT_EQ(closed.Arrived(), "");
  EXPECT_EQ(kept.Arrived(), "kept 5\n");
}

}  // namespace
