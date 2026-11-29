#include <gtest/gtest.h>

#include <cstdio>

#include "fixture_simulator.h"
#include "simulator/sim_context.h"

using namespace delta;
namespace {

TEST(IoSystemTaskTest, ReservedStdioConstants) {
  EXPECT_EQ(SimContext::kStdinFd, 0x80000000u);
  EXPECT_EQ(SimContext::kStdoutFd, 0x80000001u);
  EXPECT_EQ(SimContext::kStderrFd, 0x80000002u);

  SimFixture f;
  EXPECT_NE(f.ctx.GetFileHandle(SimContext::kStdoutFd), nullptr);
  EXPECT_NE(f.ctx.GetFileHandle(SimContext::kStderrFd), nullptr);
  EXPECT_NE(f.ctx.GetFileHandle(SimContext::kStdinFd), nullptr);
}

TEST(IoSystemTaskTest, McdBitZeroIsStandardOutput) {
  SimFixture f;
  auto channel0 = f.ctx.GetMcdFiles(0x1u);
  ASSERT_EQ(channel0.size(), 1u);
  EXPECT_EQ(channel0.front(), stdout);
}

}  // namespace
