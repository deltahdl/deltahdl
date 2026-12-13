#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_sequence_ticks.h"
#include "simulator/sim_context.h"

using namespace delta;

namespace {

TEST(SequenceAnd, EndsWhereTheLaterOperandEnds) {
  SimFixture f;
  auto* hits = RunAndFindVar(
      SequenceTickSource(
          "(te1 ##2 te2) and (te3 ##2 te4 ##2 te5)",
          DriveTicks({{1, 2, 8}, {10, 12}, {2, 3, 8}, {4, 10}, {6, 12}})),
      f, "hits");
  ASSERT_NE(hits, nullptr);
  EXPECT_EQ(hits->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("last")->value.ToUint64(), 115u);
}

TEST(SequenceAnd, RangeOperandEndsAtEachLaterTick) {
  SimFixture f;
  auto* hits = RunAndFindVar(
      SequenceTickSource(
          "(te1 ##[1:5] te2) and (te3 ##2 te4 ##2 te5)",
          DriveTicks(
              {{1, 2, 8}, {9, 10, 11, 12, 13}, {2, 3, 8}, {4, 10}, {6, 12}})),
      f, "hits");
  ASSERT_NE(hits, nullptr);
  EXPECT_EQ(hits->value.ToUint64(), 2u);
  EXPECT_EQ(f.ctx.FindVariable("last")->value.ToUint64(), 125u);
}

TEST(SequenceAnd, OneOperandMatchingAloneIsNoMatch) {
  const std::string kBody = "(te1 ##2 te2) and (te3 ##2 te4 ##2 te5)";
  SimFixture f;
  auto* first_alone = RunAndFindVar(
      SequenceTickSource(kBody, DriveTicks({{1, 2, 8}, {10, 12}, {}, {}, {}})),
      f, "hits");
  ASSERT_NE(first_alone, nullptr);
  EXPECT_EQ(first_alone->value.ToUint64(), 0u);
  SimFixture g;
  auto* second_alone = RunAndFindVar(
      SequenceTickSource(
          kBody, DriveTicks({{1, 2, 8}, {}, {2, 3, 8}, {4, 10}, {6, 12}})),
      g, "hits");
  ASSERT_NE(second_alone, nullptr);
  EXPECT_EQ(second_alone->value.ToUint64(), 0u);
}

TEST(SequenceAnd, BooleanOperandsMatchWhereBothHold) {
  SimFixture f;
  auto* hits = RunAndFindVar(
      SequenceTickSource(
          "te1 and te2",
          DriveTicks({{1, 3, 8, 14}, {1, 3, 5, 8, 9, 14}, {}, {}, {}})),
      f, "hits");
  ASSERT_NE(hits, nullptr);
  EXPECT_EQ(hits->value.ToUint64(), 4u);
  EXPECT_EQ(f.ctx.FindVariable("last")->value.ToUint64(), 135u);
}

}  // namespace
