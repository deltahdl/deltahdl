#include <gtest/gtest.h>

#include "common/types.h"
#include "simulator/sva_engine_sampling.h"

using namespace delta;

namespace {

TEST(ProceduralAssertionArgs, StaticVariableInExpressionUsesPreponed) {
  SampledValue s = SampleStaticVariable(10, SimTime{1}, 0);
  EXPECT_EQ(s.value, 10u);
  EXPECT_EQ(s.mode, SampleMode::kPreponed);
}

TEST(ProceduralAssertionArgs, StaticVariableAtTimeZeroFallsBackToTypeDefault) {
  SampledValue s = SampleStaticVariable(42, SimTime{0}, 0);
  EXPECT_EQ(s.value, 0u);
  EXPECT_EQ(s.mode, SampleMode::kDefault);
}

}  // namespace
