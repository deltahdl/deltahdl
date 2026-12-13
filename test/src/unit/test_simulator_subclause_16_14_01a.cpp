#include <gtest/gtest.h>

#include "common/types.h"
#include "simulator/sva_engine_queues.h"

using namespace delta;

namespace {

TEST(AssertStatement, ActionExecutesInReactiveRegion) {
  EXPECT_EQ(ConcurrentAssertActionRegion(), Region::kReactive);
}

}  // namespace
