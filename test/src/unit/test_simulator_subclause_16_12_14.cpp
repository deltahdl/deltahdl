#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_counter_property_counts.h"
#include "helpers_property_places.h"
#include "simulator/sva_engine_sampling.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

std::string AbortSource(const std::string& items) {
  return "module t;\n"
         "  logic clk = 0;\n"
         "  int tick = 1;\n"
         "  logic go, get, put, stop, flag, both, nv;\n"
         "  logic stop_async = 0;\n"
         "  int passes = 0;\n"
         "  int fails = 0;\n"
         "  always #5 clk = ~clk;\n"
         "  always #10 tick = tick + 1;\n"
         "  assign go = tick inside {1};\n"
         "  assign get = tick inside {2, 3};\n"
         "  assign put = tick inside {4, 6};\n"
         "  assign stop = tick inside {5};\n"
         "  assign flag = tick inside {2};\n"
         "  assign both = tick inside {3};\n"
         "  assign nv = 0;\n"
         "  initial begin\n"
         "    #47 stop_async = 1;\n"
         "    #2 stop_async = 0;\n"
         "  end\n" +
         items +
         "  initial #80 $finish;\n"
         "endmodule\n";
}

TEST(AbortProperty, SynchronousRejectReadsTheConditionAtTheTicks) {
  SimFixture f;
  auto* passes = RunAndFindVar(
      AbortSource("  p: assert property (@(posedge clk) go ##1 get[*2] |-> "
                  "sync_reject_on(stop) put[->2]) passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(passes, nullptr);
  EXPECT_EQ(passes->value.ToUint64(), 7u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 1u);
}

TEST(AbortProperty, AsynchronousRejectSeesAChangeBetweenTicks) {
  SimFixture f;
  auto* async_fails = RunAndFindVar(
      AbortSource("  p: assert property (@(posedge clk) go ##1 get[*2] |-> "
                  "reject_on(stop_async) put[->2]) passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(async_fails, nullptr);
  EXPECT_EQ(async_fails->value.ToUint64(), 7u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 1u);
  SimFixture g;
  auto* sync_holds = RunAndFindVar(
      AbortSource("  p: assert property (@(posedge clk) go ##1 get[*2] |-> "
                  "sync_reject_on(stop_async) put[->2]) passes++; else "
                  "fails++;\n"),
      g, "passes");
  ASSERT_NE(sync_holds, nullptr);
  EXPECT_EQ(sync_holds->value.ToUint64(), 8u);
  EXPECT_EQ(g.ctx.FindVariable("fails")->value.ToUint64(), 0u);
}

TEST(AbortProperty, AcceptMakesThePropertyTrueAndNotInvertsIt) {
  SimFixture f;
  auto* accepts = RunAndFindVar(
      AbortSource("  p: assert property (@(posedge clk) sync_accept_on(flag) "
                  "nv) passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(accepts, nullptr);
  EXPECT_EQ(accepts->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 7u);
  SimFixture g;
  auto* inverted = RunAndFindVar(
      AbortSource("  p: assert property (@(posedge clk) not "
                  "(sync_accept_on(flag) nv)) passes++; else fails++;\n"),
      g, "passes");
  ASSERT_NE(inverted, nullptr);
  EXPECT_EQ(inverted->value.ToUint64(), 7u);
  EXPECT_EQ(g.ctx.FindVariable("fails")->value.ToUint64(), 1u);
}

TEST(AbortProperty, TheOutermostOfNestedAbortsTakesPrecedence) {
  SimFixture f;
  auto* accept_outer = RunAndFindVar(
      AbortSource("  p: assert property (@(posedge clk) sync_accept_on(both) "
                  "sync_reject_on(both) nv) passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(accept_outer, nullptr);
  EXPECT_EQ(accept_outer->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 7u);
  SimFixture g;
  auto* reject_outer = RunAndFindVar(
      AbortSource("  p: assert property (@(posedge clk) sync_reject_on(both) "
                  "sync_accept_on(both) nv) passes++; else fails++;\n"),
      g, "passes");
  ASSERT_NE(reject_outer, nullptr);
  EXPECT_EQ(reject_outer->value.ToUint64(), 0u);
  EXPECT_EQ(g.ctx.FindVariable("fails")->value.ToUint64(), 8u);
}

constexpr const char* kPlacedStimulus =
    "  assign a = tick inside {1, 3};\n"
    "  assign b = tick inside {2, 3};\n"
    "  assign c = tick inside {2, 4};\n"
    "  assign d = tick inside {1, 2, 3};\n";

constexpr const char* kPlacedDeclarations =
    "  property q(x, y); x |-> y; endproperty\n";

const PlacedProperty kPlacedProperties[] = {
    {"accept_on (b) c", {3, 1}, 3},
    {"reject_on (b) c", {1, 3}, 1},
    {"sync_accept_on (b) c", {3, 1}, 3},
    {"sync_reject_on (b) c", {1, 3}, 1},
    {"not (accept_on (b) not c)", {1, 3}, 1},
    {"not (sync_accept_on (b) not c)", {1, 3}, 1},
    {"reject_on (a) (d |=> d)", {1, 3}, 1},
    {"accept_on (a) (d |=> !d)", {4, 0}, 4},
    {"sync_accept_on (!d) (b |=> b)", {4, 0}, 4},
    {"sync_reject_on (!d) (b |=> b)", {2, 2}, 2},
    {"accept_on (a) reject_on (b) c", {3, 1}, 3},
    {"reject_on (b) accept_on (a) c", {2, 2}, 2},
    {"sync_accept_on (a) sync_reject_on (b) c", {3, 1}, 3},
    {"sync_reject_on (b) sync_accept_on (a) c", {2, 2}, 2},
    {"(accept_on (a) c) and (reject_on (b) d)", {1, 3}, 1},
    {"(accept_on (a) !d) or (reject_on (b) !c)", {3, 1}, 3},
    {"not (accept_on (a) b)", {1, 3}, 1},
    {"a |-> reject_on (b) c", {2, 2}, 2},
    {"accept_on (b) q(a, c)", {3, 1}, 3},
    {"accept_on ($sampled(b)) c", {3, 1}, 3},
    {"accept_on (b dist {1 := 1}) c", {3, 1}, 3},
    {"reject_on (b) q(a, c)", {1, 3}, 1},
    {"accept_on (a) reject_on (b) !c", {2, 2}, 2},
    {"(accept_on (a) c) or (reject_on (b) d)", {4, 0}, 4}};

TEST(AbortProperty, AnAbortCountsInEachPlace) {
  for (const char* place : kPropertyPlaces) {
    for (const PlacedProperty& property : kPlacedProperties) {
      ExpectPropertyCountsInPlace(place, property, kPlacedStimulus,
                                  kPlacedDeclarations);
    }
  }
}

const PlacedProperty kSampledValueAborts[] = {
    {"accept_on ($past(b, 1, 1, @(posedge clk))) c", {3, 1}, 3},
    {"sync_accept_on ($past(b, 1, 1, @(posedge clk))) c", {3, 1}, 3},
    {"accept_on ($rose(b, @(posedge clk))) c", {2, 2}, 2},
    {"sync_accept_on ($rose(b, @(posedge clk))) c", {2, 2}, 2},
    {"reject_on ($rose(b, @(posedge clk))) d", {2, 2}, 2},
    {"sync_reject_on ($rose(b, @(posedge clk))) d", {2, 2}, 2},
    {"reject_on ($fell(!d, @(posedge clk))) b", {2, 2}, 2},
    {"sync_reject_on ($fell(!d, @(posedge clk))) b", {2, 2}, 2},
    {"accept_on ($stable(d, @(posedge clk))) c", {3, 1}, 3},
    {"sync_accept_on ($stable(d, @(posedge clk))) c", {3, 1}, 3},
    {"reject_on ($changed(d, @(posedge clk))) d", {2, 2}, 2},
    {"sync_reject_on ($changed(d, @(posedge clk))) d", {2, 2}, 2}};

TEST(AbortProperty,
     DISABLED_ASampledValueFunctionInAnAbortConditionTakesItsValue) {
  for (const char* place : kPropertyPlaces) {
    for (const PlacedProperty& property : kSampledValueAborts) {
      ExpectPropertyCountsInPlace(place, property, kPlacedStimulus);
    }
  }
}

TEST(AbortProperty,
     DISABLED_AcceptOnReadsTheSampledValueOfAConditionUpdatedAtTheTick) {
  ExpectCounterPropertyCounts("accept_on (v == 5) (1 ##1 (v == 0))", 2, 7);
}

TEST(AbortProperty,
     DISABLED_RejectOnReadsTheSampledValueOfAConditionUpdatedAtTheTick) {
  ExpectCounterPropertyCounts("reject_on (v == 5) (1 ##1 (v > 0))", 7, 2);
}

TEST(AbortProperty,
     ASynchronousAbortReadsTheSampledValueOfAConditionUpdatedAtTheTick) {
  ExpectCounterPropertyCounts("sync_accept_on (v == 5) (1 ##1 (v == 0))", 2, 7);
  ExpectCounterPropertyCounts("sync_reject_on (v == 5) (1 ##1 (v > 0))", 7, 2);
}

TEST(AbortProperty, DISABLED_AnAbortCountsInACompilationUnitProperty) {
  for (const PlacedProperty& property : kPlacedProperties) {
    ExpectPropertyCountsInPlace("unit", property, kPlacedStimulus,
                                kPlacedDeclarations);
  }
}

TEST(AbortProperty, AsynchronousRejectSeesAChangeOfAPackagesVariable) {
  SimFixture f;
  auto* passes = RunAndFindVar(
      "package pk;\n"
      "  logic stop = 0;\n"
      "endpackage\n" +
          AbortSource(
              "  initial begin\n"
              "    #47 pk::stop = 1;\n"
              "    #2 pk::stop = 0;\n"
              "  end\n"
              "  p: assert property (@(posedge clk) go ##1 get[*2] |-> "
              "reject_on(pk::stop) put[->2]) passes++; else fails++;\n"),
      f, "passes");
  ASSERT_NE(passes, nullptr);
  EXPECT_EQ(passes->value.ToUint64(), 7u);
  EXPECT_EQ(f.ctx.FindVariable("fails")->value.ToUint64(), 1u);
}

TEST(AbortProperty, AnAbortDecidesAnAttemptThatNoLaterTickReaches) {
  EXPECT_EQ(CountBeforeAFourthTick("accept_on (done) s_nexttime[3] 1'b1"),
            (PlaceCounts{3, 0}));
  EXPECT_EQ(CountBeforeAFourthTick("reject_on (done) nexttime[3] 1'b1"),
            (PlaceCounts{0, 3}));
}

}  // namespace
