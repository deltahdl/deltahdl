#include <gtest/gtest.h>

#include <array>
#include <cstddef>

#include "common/types.h"

using namespace delta;

namespace {

std::array<Region, kRegionCount> AllRegions() {
  std::array<Region, kRegionCount> regions{};
  for (std::size_t i = 0; i < kRegionCount; ++i) {
    regions[i] = static_cast<Region>(i);
  }
  return regions;
}

bool ExpectedIterative(Region r) {
  switch (r) {
    case Region::kActive:
    case Region::kInactive:
    case Region::kPreNBA:
    case Region::kNBA:
    case Region::kPostNBA:
    case Region::kPreObserved:
    case Region::kObserved:
    case Region::kPostObserved:
    case Region::kReactive:
    case Region::kReInactive:
    case Region::kPreReNBA:
    case Region::kReNBA:
    case Region::kPostReNBA:
    case Region::kPrePostponed:
      return true;
    default:
      return false;
  }
}

}  // namespace

TEST(ActiveAndReactiveRegionSetsSim, IterativeRegionsMembership) {
  for (Region r : AllRegions()) {
    EXPECT_EQ(IsIterativeRegion(r), ExpectedIterative(r))
        << "region ordinal " << static_cast<int>(r);
  }
}
