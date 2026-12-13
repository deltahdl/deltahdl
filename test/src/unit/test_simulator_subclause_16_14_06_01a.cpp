#include <gtest/gtest.h>

#include <cstdint>
#include <limits>

#include "common/types.h"
#include "simulator/sva_engine_sampling.h"

using namespace delta;

namespace {

TEST(ProceduralAssertionArgs, StaticVariableInExpressionUsesPreponed) {
  SampledValue s = SampleStaticVariable(10, SimTime{1}, 0);
  EXPECT_EQ(s.value, 10u);
  EXPECT_EQ(s.mode, SampleMode::kPreponed);
}

TEST(ProceduralAssertionArgs,
     ProceduralExecutionAffectsActivationNotCompletion) {
  EXPECT_TRUE(
      ProceduralExecutionAffects(ProceduralExecutionEffect::kActivation, true));

  EXPECT_FALSE(
      ProceduralExecutionAffects(ProceduralExecutionEffect::kCompletion, true));

  EXPECT_TRUE(ProceduralExecutionAffects(ProceduralExecutionEffect::kActivation,
                                         false));
  EXPECT_TRUE(ProceduralExecutionAffects(ProceduralExecutionEffect::kCompletion,
                                         false));
}

TEST(ProceduralAssertionArgs,
     ActionBlockArgumentSamplingMatchesAssertionArgument) {
  SampledValue arg = SampleProceduralAssertionArgument(5);
  SampledValue ab = SampleProceduralAssertionActionBlockArgument(5);

  EXPECT_EQ(ab.value, arg.value);
  EXPECT_EQ(ab.mode, arg.mode);
}

TEST(ProceduralAssertionArgs, ActionBlockCannotModifyCapturedArgument) {
  EXPECT_FALSE(ActionBlockMayModifyArgument());
}

TEST(ProceduralAssertionArgs, EnclosingConditionalUsesCurrentValueNotSampled) {
  uint64_t guard = ReadProceduralConditionalGuard(1, 0);
  EXPECT_EQ(guard, 1u);

  uint64_t guard2 = ReadProceduralConditionalGuard(0, 1);
  EXPECT_EQ(guard2, 0u);
}

TEST(ProceduralAssertionArgs, AssertionExpressionStillUsesSampledValues) {
  EXPECT_TRUE(ConcurrentTimingUsesSampledValues(AssertionTiming::kConcurrent));
}

TEST(ProceduralAssertionArgs, StaticVariableAtTimeZeroFallsBackToTypeDefault) {
  SampledValue s = SampleStaticVariable(42, SimTime{0}, 0);
  EXPECT_EQ(s.value, 0u);
  EXPECT_EQ(s.mode, SampleMode::kDefault);
}

TEST(ProceduralAssertionArgs, ImmediateTimingDoesNotUseSampledValues) {
  EXPECT_FALSE(ConcurrentTimingUsesSampledValues(AssertionTiming::kImmediate));
}

TEST(ProceduralAssertionArgs, ActionBlockArgumentRemainsConstantAfterMature) {
  SampledValue captured = SampleProceduralAssertionActionBlockArgument(11);

  SampledValue post = ProceduralArgumentValueAfterMature(captured, 0);
  EXPECT_EQ(post.value, 11u);
  EXPECT_EQ(post.mode, SampleMode::kCurrent);
}

TEST(ProceduralAssertionArgs, SnapshotCapturesBoundaryValuesExactly) {
  SampledValue lo = SampleProceduralAssertionArgument(0);
  EXPECT_EQ(lo.value, 0u);
  EXPECT_EQ(lo.mode, SampleMode::kCurrent);

  uint64_t max = std::numeric_limits<uint64_t>::max();
  SampledValue hi = SampleProceduralAssertionArgument(max);
  EXPECT_EQ(hi.value, max);
  EXPECT_EQ(hi.mode, SampleMode::kCurrent);
}

}  // namespace
