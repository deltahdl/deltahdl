#include <gtest/gtest.h>
#include <stdio.h>
#include <unistd.h>

#include <array>
#include <cstdio>
#include <ios>
#include <sstream>
#include <string>

#include "driver/standard_output.h"
#include "helpers_captured_output.h"

using namespace delta;

namespace {

class StandardOutput : public ::testing::Test {
 protected:
  void SetUp() override {
    ASSERT_EQ(pipe(ends_.data()), 0);
    file_ = fdopen(ends_[1], "w");
    ASSERT_NE(file_, nullptr);
  }

  void TearDown() override {
    std::fclose(file_);
    close(ends_[0]);
  }

  int StatusAfter(int status) {
    CaptureStderr();
    const int kStatus = StatusAfterOutput(status, stream_, file_);
    err_ = GetCapturedStderr();
    return kStatus;
  }

  std::array<int, 2> ends_{};
  std::FILE* file_ = nullptr;
  std::ostringstream stream_;
  std::string err_;
};

TEST_F(StandardOutput, WrittenInFullKeepsTheStatus) {
  std::fputs("text", file_);
  EXPECT_EQ(StatusAfter(0), 0);
  EXPECT_EQ(StatusAfter(3), 3);
  EXPECT_EQ(err_, "");
}

TEST_F(StandardOutput, StreamThatFailedFailsTheRun) {
  stream_.setstate(std::ios::badbit);
  EXPECT_EQ(StatusAfter(0), 1);
  EXPECT_EQ(err_,
            "error: standard output was not written in full: an earlier write "
            "failed\n");
  EXPECT_EQ(StatusAfter(3), 3);
}

TEST_F(StandardOutput, FileThatFailedFailsTheRun) {
  EXPECT_EQ(std::fgetc(file_), EOF);
  EXPECT_EQ(StatusAfter(0), 1);
  EXPECT_EQ(err_,
            "error: standard output was not written in full: an earlier write "
            "failed\n");
}

TEST_F(StandardOutput, FlushThatFailsFailsTheRunWithItsReason) {
  std::fputs("text", file_);
  ASSERT_EQ(dup2(ends_[0], ends_[1]), ends_[1]);
  EXPECT_EQ(StatusAfter(0), 1);
  EXPECT_EQ(err_,
            "error: standard output was not written in full: Bad file "
            "descriptor\n");
}

}  // namespace
