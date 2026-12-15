#include <gtest/gtest.h>

#include <cstdio>
#include <ios>
#include <iostream>
#include <sstream>
#include <streambuf>
#include <string>

#include "driver/standard_output.h"
#include "fixture_file_size_limit.h"
#include "fixture_scratch_dir.h"

using namespace delta;

namespace {

class StandardOutput : public ::testing::Test {
 protected:
  ~StandardOutput() override { std::fclose(file_); }

  int StatusAfter(int status) {
    testing::internal::CaptureStderr();
    const int kStatus = StatusAfterOutput(status, stream_, file_);
    err_ = testing::internal::GetCapturedStderr();
    return kStatus;
  }

  ScratchDir tmp_;
  std::string path_ = tmp_.Write("out.txt", "").string();
  std::FILE* file_ = std::fopen(path_.c_str(), "r+");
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
  file_ = std::freopen(path_.c_str(), "r", file_);
  ASSERT_NE(file_, nullptr);
  EXPECT_EQ(std::fputc('a', file_), EOF);
  EXPECT_EQ(StatusAfter(0), 1);
  EXPECT_EQ(err_,
            "error: standard output was not written in full: an earlier write "
            "failed\n");
}

TEST_F(StandardOutput, FlushThatFailsFailsTheRunWithItsReason) {
  std::fputs("text", file_);
  int status = -1;
  std::ostringstream reported;
  std::streambuf* shown = std::cerr.rdbuf(reported.rdbuf());
  {
    const FileSizeLimit kLimit(0);
    status = StatusAfterOutput(0, stream_, file_);
  }
  std::cerr.rdbuf(shown);
  EXPECT_EQ(status, 1);
  EXPECT_EQ(reported.str(),
            "error: standard output was not written in full: File too "
            "large\n");
}

}  // namespace
