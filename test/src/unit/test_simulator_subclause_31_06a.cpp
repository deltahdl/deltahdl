#include <gtest/gtest.h>

#include "common/types.h"
#include "simulator/specify_timing_check.h"

using namespace delta;

namespace {

TEST(NotifierUpdate, ZeroTogglesToOne) {
  Logic4Word before{0, 0};
  auto after = ToggleNotifierOnViolation(before);
  EXPECT_EQ(after.aval, 1u);
  EXPECT_EQ(after.bval, 0u);
}

TEST(NotifierUpdate, OneTogglesToZero) {
  Logic4Word before{1, 0};
  auto after = ToggleNotifierOnViolation(before);
  EXPECT_EQ(after.aval, 0u);
  EXPECT_EQ(after.bval, 0u);
}

TEST(NotifierUpdate, XResolvesToKnownScalar) {
  Logic4Word before{1, 1};
  auto after = ToggleNotifierOnViolation(before);
  EXPECT_EQ(after.bval, 0u);
  EXPECT_LE(after.aval, 1u);
}

TEST(NotifierUpdate, ZRemainsZ) {
  Logic4Word before{0, 1};
  auto after = ToggleNotifierOnViolation(before);
  EXPECT_EQ(after.aval, 0u);
  EXPECT_EQ(after.bval, 1u);
}

}  // namespace
