#include <gtest/gtest.h>

#include <type_traits>

#include "simulator/svdpi.h"

namespace {

TEST(SvdpiHContents, TheFileProvidesConstantsStructuresAndRoutines) {
  EXPECT_EQ(sv_x, 3);
  EXPECT_EQ(sv_scaled_real_time, 1);
  svLogicVecVal chunk = {};
  chunk.aval = 1;
  chunk.bval = 1;
  EXPECT_EQ(chunk.aval + chunk.bval, 2u);
  svTimeVal time = {};
  time.type = sv_sim_time;
  EXPECT_EQ(time.type, sv_sim_time);
  EXPECT_TRUE((std::is_same<decltype(svDpiVersion()), const char*>::value));
  EXPECT_GT(sizeof(&svGetScope), 0u);
}

}  // namespace
