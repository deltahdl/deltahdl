#include <gtest/gtest.h>

#include <cerrno>
#include <cstddef>
#include <string>

#include "driver/deep_stack.h"

using namespace delta;

namespace {

constexpr std::size_t kMebibyte = std::size_t{1} << 20U;

struct StackRun {
  int status = -1;
  bool ran = false;
  std::string err;

  explicit StackRun(std::size_t stack_bytes) {
    testing::internal::CaptureStderr();
    status = RunOnStackOf(stack_bytes, [this] {
      ran = true;
      return 7;
    });
    err = testing::internal::GetCapturedStderr();
  }
};

TEST(DeepStack, TheStatusOfTheRunIsGivenBack) {
  const StackRun kRun(8 * kMebibyte);
  EXPECT_EQ(kRun.status, 7);
  EXPECT_TRUE(kRun.ran);
  EXPECT_EQ(kRun.err, "");
}

TEST(DeepStack, TheRunCanUseTheStackItAskedFor) {
  EXPECT_EQ(RunOnStackOf(64 * kMebibyte,
                         [] {
                           volatile char filled[48 * kMebibyte];
                           for (std::size_t i = 0; i < sizeof filled;
                                i += 4096) {
                             filled[i] = 1;
                           }
                           return static_cast<int>(filled[0]);
                         }),
            1);
}

TEST(DeepStack, AStackSizeTheSystemRefusesStopsTheRun) {
  const StackRun kRun(1);
  EXPECT_EQ(kRun.status, 1);
  EXPECT_FALSE(kRun.ran);
  EXPECT_EQ(kRun.err,
            "error: cannot run the simulation on a stack of 1 bytes: Invalid "
            "argument (error " +
                std::to_string(EINVAL) + ")\n");
}

TEST(DeepStack, AThreadThatCannotBeStartedStopsTheRun) {
  constexpr std::size_t kTooMuch = std::size_t{1} << 60U;
  const StackRun kRun(kTooMuch);
  EXPECT_EQ(kRun.status, 1);
  EXPECT_FALSE(kRun.ran);
  EXPECT_EQ(kRun.err.rfind("error: cannot run the simulation on a stack of " +
                               std::to_string(kTooMuch) + " bytes: ",
                           0),
            0U)
      << kRun.err;
}

}  // namespace
