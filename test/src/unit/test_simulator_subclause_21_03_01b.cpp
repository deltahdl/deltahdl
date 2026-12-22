#include <gtest/gtest.h>

#include <cstddef>
#include <cstdio>
#include <string>

#include "fixture_memory_files.h"
#include "fixture_simulator.h"
#include "helpers_captured_output.h"

using namespace delta;

namespace {

TEST(OpeningAndClosingFiles, DISABLED_NoOutputReachesStdoutAfterItIsClosed) {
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

TEST(OpeningAndClosingFiles, DISABLED_NoOutputReachesStderrAfterItIsClosed) {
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

}  // namespace
