#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_property_places.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

std::string ImplicationSource(const std::string& items) {
  return "module t;\n"
         "  logic clk = 0;\n"
         "  int tick = 1;\n"
         "  logic req, gnt, ack, done, late;\n"
         "  int passes = 0;\n"
         "  int fails = 0;\n"
         "  always #5 clk = ~clk;\n"
         "  always #10 tick = tick + 1;\n"
         "  assign req = tick inside {1, 2, 4};\n"
         "  assign gnt = tick inside {1, 4};\n"
         "  assign ack = tick inside {2, 3};\n"
         "  assign done = tick inside {2, 3};\n"
         "  assign late = tick inside {2};\n" +
         items +
         "  initial #40 $finish;\n"
         "endmodule\n";
}

TEST(ImplicationProperty, OverlappedConsequentBeginsAtTheMatchEndPoint) {
  SimFixture f;
  auto* passes = RunAndFindVar(
      ImplicationSource("  p: assert property (@(posedge clk) req |-> gnt) "
                        "passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(passes, nullptr);
  EXPECT_EQ(passes->value.ToUint64(), 3u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 1u);
}

TEST(ImplicationProperty, NonoverlappedConsequentBeginsAtTheNextTick) {
  SimFixture f;
  auto* passes = RunAndFindVar(
      ImplicationSource("  p: assert property (@(posedge clk) req |=> gnt) "
                        "passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(passes, nullptr);
  EXPECT_EQ(passes->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 2u);
  f.ctx.RunFinalBlocks();
  EXPECT_EQ(passes->value.ToUint64(), 2u);
}

TEST(ImplicationProperty, EveryMatchOfTheAntecedentMustHold) {
  SimFixture f;
  auto* passes = RunAndFindVar(
      ImplicationSource("  p: assert property (@(posedge clk) (req ##[1:2] "
                        "ack) |-> done) passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(passes, nullptr);
  EXPECT_EQ(passes->value.ToUint64(), 3u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 0u);
  f.ctx.RunFinalBlocks();
  EXPECT_EQ(passes->value.ToUint64(), 4u);
  SimFixture g;
  auto* one_fails = RunAndFindVar(
      ImplicationSource("  p: assert property (@(posedge clk) (req ##[1:2] "
                        "ack) |-> late) passes++; else fails++;\n"),
      g, "passes");
  ASSERT_NE(one_fails, nullptr);
  EXPECT_EQ(one_fails->value.ToUint64(), 1u);
  EXPECT_EQ(g.ctx.FindVariable("fails")->value.ToUint64(), 2u);
}

TEST(ImplicationProperty, ConsequentIsAnyProperty) {
  SimFixture f;
  auto* passes = RunAndFindVar(
      ImplicationSource("  p: assert property (@(posedge clk) req |-> gnt or "
                        "ack) passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(passes, nullptr);
  EXPECT_EQ(passes->value.ToUint64(), 4u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 0u);
}

constexpr const char* kPlacedStimulus =
    "  assign a = tick inside {1, 3};\n"
    "  assign b = tick inside {2, 3};\n"
    "  assign c = tick inside {2, 4};\n"
    "  assign d = tick inside {1, 2, 3};\n";

constexpr const char* kPlacedDeclarations =
    "  property q(x, y); x |-> y; endproperty\n";

const PlacedProperty kPlacedProperties[] = {{"a |-> c", {2, 2}, 2},
                                            {"a |=> c", {4, 0}, 4},
                                            {"a ##1 1 |-> c", {4, 0}, 4},
                                            {"a ##1 b |-> c", {4, 0}, 4},
                                            {"a ##1 b |=> c", {3, 1}, 3},
                                            {"a ##1 b ##1 1 |-> c", {3, 1}, 3},
                                            {"d ##[0:1] b |-> c", {2, 2}, 2},
                                            {"b[*0:1] ##1 1 |-> c", {1, 3}, 1},
                                            {"b[*0] ##1 1 |-> c", {2, 2}, 2},
                                            {"a |-> b ##1 c", {3, 1}, 3},
                                            {"a |-> not (b ##1 c)", {3, 1}, 3},
                                            {"a |=> b |=> c", {3, 1}, 3},
                                            {"d |-> q(b, c)", {3, 1}, 3},
                                            {"d ##0 b[*2] |-> c", {3, 1}, 3},
                                            {"d |-> b[*2] |-> c", {3, 1}, 3}};

TEST(ImplicationProperty, AnImplicationCountsInEachPlace) {
  for (const char* place : kPropertyPlaces) {
    for (const PlacedProperty& property : kPlacedProperties) {
      ExpectPropertyCountsInPlace(place, property, kPlacedStimulus,
                                  kPlacedDeclarations);
    }
  }
}

const PlacedProperty kEmptyMatchProperties[] = {{"b[*0:1] |=> c", {1, 3}, 1},
                                                {"b[*0] |=> c", {2, 2}, 2}};

TEST(ImplicationProperty,
     DISABLED_AnEmptyMatchStartsANonoverlappedConsequentAtItsTickInEachPlace) {
  for (const char* place : kPropertyPlaces) {
    for (const PlacedProperty& property : kEmptyMatchProperties) {
      ExpectPropertyCountsInPlace(place, property, kPlacedStimulus);
    }
  }
}

TEST(ImplicationProperty,
     DISABLED_AnImplicationCountsInACompilationUnitProperty) {
  for (const PlacedProperty& property : kPlacedProperties) {
    ExpectPropertyCountsInPlace("unit", property, kPlacedStimulus,
                                kPlacedDeclarations);
  }
}

}  // namespace
