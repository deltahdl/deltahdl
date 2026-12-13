#include <gtest/gtest.h>

#include "common/types.h"
#include "simulator/sva_engine_queues.h"

using namespace delta;

namespace {

TEST(ExpectStatement, ResumesAfterObservedInReactiveRegion) {
  EXPECT_EQ(ExpectResumeRegion(), Region::kReactive);
}

}  // namespace
