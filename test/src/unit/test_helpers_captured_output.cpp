#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>
#include <sys/resource.h>
#include <unistd.h>

#include <cstdio>
#include <string>

#include "helpers_captured_output.h"

namespace {

class DescriptorLimit {
 public:
  explicit DescriptorLimit(rlim_t descriptors) {
    EXPECT_EQ(getrlimit(RLIMIT_NOFILE, &before_), 0);
    rlimit lowered = before_;
    lowered.rlim_cur = descriptors;
    EXPECT_EQ(setrlimit(RLIMIT_NOFILE, &lowered), 0);
  }
  DescriptorLimit(const DescriptorLimit&) = delete;
  DescriptorLimit& operator=(const DescriptorLimit&) = delete;
  ~DescriptorLimit() { EXPECT_EQ(setrlimit(RLIMIT_NOFILE, &before_), 0); }

 private:
  rlimit before_{};
};

constexpr int kHighDescriptor = 60;

TEST(CapturedOutputText, HoldsWhatWasPrinted) {
  CaptureStdout();
  std::printf("printed");
  EXPECT_EQ(GetCapturedStdout(), "printed");
}

void CaptureWithNoDescriptorLeft() {
  const DescriptorLimit kLimit(0);
  CapturedOutput captured(stdout, STDOUT_FILENO);
}

TEST(CapturedOutputText, APipeThatCannotBeMadeFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(CaptureWithNoDescriptorLeft(),
                          "cannot make a pipe while capturing descriptor 1: "
                          "Too many open files");
}

void CaptureAClosedDescriptor() {
  CapturedOutput captured(stdout, kHighDescriptor);
}

TEST(CapturedOutputText, ADescriptorThatCannotBeSavedFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(CaptureAClosedDescriptor(),
                          "cannot save the descriptor while capturing "
                          "descriptor 60: Bad file descriptor");
}

void CaptureADescriptorPastTheLimit() {
  const DescriptorLimit kLimit(kHighDescriptor);
  CapturedOutput captured(stdout, kHighDescriptor);
}

TEST(CapturedOutputText, ADescriptorThatCannotBePointedAtThePipeFailsTheCase) {
  ASSERT_EQ(dup2(STDOUT_FILENO, kHighDescriptor), kHighDescriptor);
  EXPECT_NONFATAL_FAILURE(CaptureADescriptorPastTheLimit(),
                          "cannot point the descriptor at the pipe while "
                          "capturing descriptor 60: Bad file descriptor");
  close(kHighDescriptor);
}

void RestoreADescriptorPastTheLimit(std::string& text) {
  CapturedOutput captured(stdout, kHighDescriptor);
  EXPECT_EQ(write(kHighDescriptor, "kept", 4), 4);
  const DescriptorLimit kLimit(kHighDescriptor);
  text = captured.Finish();
}

TEST(CapturedOutputText, ADescriptorThatCannotBeRestoredFailsTheCase) {
  ASSERT_EQ(dup2(STDOUT_FILENO, kHighDescriptor), kHighDescriptor);
  std::string text;
  EXPECT_NONFATAL_FAILURE(RestoreADescriptorPastTheLimit(text),
                          "cannot restore the descriptor while capturing "
                          "descriptor 60: Bad file descriptor");
  EXPECT_EQ(text, "kept");
}

}  // namespace
