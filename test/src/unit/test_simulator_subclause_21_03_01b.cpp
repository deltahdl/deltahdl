#include <gtest/gtest.h>

#include <cstdio>
#include <string>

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

}  // namespace
