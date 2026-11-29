#include <gtest/gtest.h>

#include <type_traits>

#include "simulator/svdpi.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

TEST(TimeInADesign, TheTimeStructureIsThatOfVpi) {
  EXPECT_TRUE((std::is_same_v<svTimeVal, s_vpi_time>));
  EXPECT_EQ(sv_scaled_real_time, vpiScaledRealTime);
  EXPECT_EQ(sv_sim_time, vpiSimTime);
}

TEST(TimeInADesign, TheFunctionsHaveTheirPrototypes) {
  EXPECT_TRUE((std::is_same_v<decltype(svGetTime), int(svScope, svTimeVal*)>));
  EXPECT_TRUE((std::is_same_v<decltype(svGetTimeUnit), int(svScope, int*)>));
  EXPECT_TRUE(
      (std::is_same_v<decltype(svGetTimePrecision), int(svScope, int*)>));
}

}  // namespace
}  // namespace delta
