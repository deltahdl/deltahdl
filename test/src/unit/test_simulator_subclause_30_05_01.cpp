#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "common/types.h"
#include "fixture_path_delay_run.h"
#include "fixture_simulator.h"
#include "fixture_specify_path_decl.h"
#include "helpers_preprocess_and_get.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/specify_path_delay.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(SpecifyPathDelaySim, SixDelayPathSimulates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t(input a, output b);\n"
      "  logic [7:0] x;\n"
      "  specify\n"
      "    (a *> b) = (1, 2, 3, 4, 5, 6);\n"
      "  endspecify\n"
      "  initial x = 8'd42;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(SpecifyPathDelaySim, SingleValueIgnoresDelayMode) {
  for (auto mode : {DelayMode::kMin, DelayMode::kTyp, DelayMode::kMax}) {
    SimFixture f;
    f.ctx.SetDelayMode(mode);
    auto* e = ParseExprFrom("7", f);
    ASSERT_NE(e, nullptr);
    auto val = EvalExpr(e, f.ctx, f.arena, 32);
    EXPECT_EQ(val.ToUint64(), 7u);
  }
}

TEST(SpecifyPathDelaySim, ClampPathDelayNegativeIsZero) {
  EXPECT_EQ(ClampPathDelay(-1), 0u);
  EXPECT_EQ(ClampPathDelay(-5), 0u);
  EXPECT_EQ(ClampPathDelay(INT64_MIN), 0u);
}

TEST(SpecifyPathDelaySim, ClampPathDelayZeroPasses) {
  EXPECT_EQ(ClampPathDelay(0), 0u);
}

TEST(SpecifyPathDelaySim, ClampPathDelayPositivePasses) {
  EXPECT_EQ(ClampPathDelay(1), 1u);
  EXPECT_EQ(ClampPathDelay(42), 42u);
  EXPECT_EQ(ClampPathDelay(INT64_MAX), static_cast<uint64_t>(INT64_MAX));
}

TEST(SpecifyPathDelayFromSource, SpecparamDelaysDistributeAcrossTransitions) {
  SimFixture f;
  auto c = ElaboratePathDecl(
      "input a, output b",
      "    specparam tr = 3, tf = 5;\n    (a => b) = (tr, tf);", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  ASSERT_EQ(c.decl->delays.size(), 2u);
  LowerAndRun(c.design, f);
  PathDelay pd = BuildPathDelayFromDecl(*c.decl, f.ctx, f.arena);
  EXPECT_EQ(pd.delay_count, 2u);
  EXPECT_EQ(pd.delays[0], 3u);
  EXPECT_EQ(pd.delays[1], 5u);
  EXPECT_EQ(pd.delays[2], 3u);
  EXPECT_EQ(pd.delays[4], 5u);
}

TEST(SpecifyPathDelayFromSource, SpecparamNegativeDelayBecomesZero) {
  SimFixture f;
  auto c = ElaboratePathDecl("input a, output b",
                             "    specparam d = -5;\n    (a => b) = d;", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  LowerAndRun(c.design, f);
  PathDelay pd = BuildPathDelayFromDecl(*c.decl, f.ctx, f.arena);
  for (int i = 0; i < 6; ++i) EXPECT_EQ(pd.delays[i], 0u) << "slot " << i;
}

TEST(SpecifyPathDelayFromSource, SpecparamMinTypMaxSelectsTypical) {
  SimFixture f;
  auto c = ElaboratePathDecl(
      "input a, output b",
      "    specparam lo = 1, mid = 2, hi = 3;\n    (a => b) = lo:mid:hi;", f);
  ASSERT_NE(c.decl, nullptr);
  ASSERT_NE(c.design, nullptr);
  LowerAndRun(c.design, f);
  PathDelay pd = BuildPathDelayFromDecl(*c.decl, f.ctx, f.arena);
  for (int i = 0; i < 6; ++i) EXPECT_EQ(pd.delays[i], 2u) << "slot " << i;
}

TEST(SpecifyPathDelayFromSource, OneDelayFillsAllBasicTransitions) {
  SimFixture f;
  const auto* decl = FirstPathDecl("    (a => b) = 7;", f);
  ASSERT_NE(decl, nullptr);
  ASSERT_EQ(decl->delays.size(), 1u);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  EXPECT_EQ(pd.delay_count, 1u);
  for (int i = 0; i < 6; ++i) EXPECT_EQ(pd.delays[i], 7u) << "slot " << i;
}

TEST(SpecifyPathDelayFromSource, TwoDelaysSplitRiseAndFall) {
  SimFixture f;
  const auto* decl = FirstPathDecl("    (a => b) = (3, 5);", f);
  ASSERT_NE(decl, nullptr);
  ASSERT_EQ(decl->delays.size(), 2u);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  EXPECT_EQ(pd.delay_count, 2u);
  EXPECT_EQ(pd.delays[0], 3u);
  EXPECT_EQ(pd.delays[1], 5u);
  EXPECT_EQ(pd.delays[2], 3u);
  EXPECT_EQ(pd.delays[3], 3u);
  EXPECT_EQ(pd.delays[4], 5u);
  EXPECT_EQ(pd.delays[5], 5u);
}

TEST(SpecifyPathDelayFromSource, ThreeDelaysAddZColumn) {
  SimFixture f;
  const auto* decl = FirstPathDecl("    (a => b) = (2, 4, 6);", f);
  ASSERT_NE(decl, nullptr);
  ASSERT_EQ(decl->delays.size(), 3u);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  EXPECT_EQ(pd.delay_count, 3u);
  EXPECT_EQ(pd.delays[0], 2u);
  EXPECT_EQ(pd.delays[1], 4u);
  EXPECT_EQ(pd.delays[2], 6u);
  EXPECT_EQ(pd.delays[3], 2u);
  EXPECT_EQ(pd.delays[4], 6u);
  EXPECT_EQ(pd.delays[5], 4u);
}

TEST(SpecifyPathDelayFromSource, SixDelaysKeepBasicSlots) {
  SimFixture f;
  const auto* decl =
      FirstPathDecl("    (a => b) = (10, 11, 12, 13, 14, 15);", f);
  ASSERT_NE(decl, nullptr);
  ASSERT_EQ(decl->delays.size(), 6u);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  EXPECT_EQ(pd.delay_count, 6u);
  for (int i = 0; i < 6; ++i) {
    EXPECT_EQ(pd.delays[i], static_cast<uint64_t>(10 + i)) << "slot " << i;
  }
}

TEST(SpecifyPathDelayFromSource, TwelveDelaysAreCarriedVerbatim) {
  SimFixture f;
  const auto* decl = FirstPathDecl(
      "    (a => b) = (20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31);", f);
  ASSERT_NE(decl, nullptr);
  ASSERT_EQ(decl->delays.size(), 12u);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  EXPECT_EQ(pd.delay_count, 12u);
  for (int i = 0; i < 12; ++i) {
    EXPECT_EQ(pd.delays[i], static_cast<uint64_t>(20 + i)) << "slot " << i;
  }
}

TEST(SpecifyPathDelayFromSource, NegativeSingleDelayBecomesZero) {
  SimFixture f;
  const auto* decl = FirstPathDecl("    (a => b) = -5;", f);
  ASSERT_NE(decl, nullptr);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  for (int i = 0; i < 6; ++i) EXPECT_EQ(pd.delays[i], 0u) << "slot " << i;
}

TEST(SpecifyPathDelayFromSource, NegativeAndPositiveMixClampsOnlyNegative) {
  SimFixture f;
  const auto* decl = FirstPathDecl("    (a => b) = (-3, 5);", f);
  ASSERT_NE(decl, nullptr);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  EXPECT_EQ(pd.delays[0], 0u);
  EXPECT_EQ(pd.delays[1], 5u);
  EXPECT_EQ(pd.delays[2], 0u);
  EXPECT_EQ(pd.delays[4], 5u);
}

TEST(SpecifyPathDelayFromSource, MinTypMaxSelectsTypicalByDefault) {
  SimFixture f;
  const auto* decl = FirstPathDecl("    (a => b) = 1:2:3;", f);
  ASSERT_NE(decl, nullptr);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  for (int i = 0; i < 6; ++i) EXPECT_EQ(pd.delays[i], 2u) << "slot " << i;
}

TEST(SpecifyPathDelayFromSource, MinTypMaxSelectsMinimumInMinMode) {
  SimFixture f;
  f.ctx.SetDelayMode(DelayMode::kMin);
  const auto* decl = FirstPathDecl("    (a => b) = 1:2:3;", f);
  ASSERT_NE(decl, nullptr);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  for (int i = 0; i < 6; ++i) EXPECT_EQ(pd.delays[i], 1u) << "slot " << i;
}

TEST(SpecifyPathDelayFromSource, MinTypMaxSelectsMaximumInMaxMode) {
  SimFixture f;
  f.ctx.SetDelayMode(DelayMode::kMax);
  const auto* decl = FirstPathDecl("    (a => b) = 1:2:3;", f);
  ASSERT_NE(decl, nullptr);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  for (int i = 0; i < 6; ++i) EXPECT_EQ(pd.delays[i], 3u) << "slot " << i;
}

TEST(SpecifyPathDelayFromSource, NegativeTypicalMemberClampsToZero) {
  SimFixture f;
  const auto* decl = FirstPathDecl("    (a => b) = -9:-4:-1;", f);
  ASSERT_NE(decl, nullptr);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  for (int i = 0; i < 6; ++i) EXPECT_EQ(pd.delays[i], 0u) << "slot " << i;
}

std::string BufferWithPathDelay(const std::string& specparam,
                                const std::string& delay) {
  return "`timescale 1ns / 1ps\n"
         "module mybuf(input a, output y);\n"
         "  assign y = a;\n"
         "  specify\n" +
         specparam + "    (a => y) = " + delay +
         ";\n"
         "  endspecify\n"
         "endmodule\n"
         "module t;\n"
         "  logic a;\n"
         "  wire y;\n"
         "  mybuf u(.a(a), .y(y));\n"
         "  always @(y) if ($realtime > 0) $display(\"t=%g y=%b\", $realtime,"
         " y);\n"
         "  initial begin\n"
         "    a = 0;\n"
         "    #10 a = 1;\n"
         "    #10 a = 0;\n"
         "  end\n"
         "endmodule\n";
}

TEST(SpecifyPathDelayFromSource, RealSpecparamDelayCountsTheModuleUnit) {
  SimFixture f;
  EXPECT_EQ(PreprocessAndCapture(
                BufferWithPathDelay("    specparam tr = 2.5;\n", "tr"), f),
            "t=2.5 y=0\nt=12.5 y=1\nt=22.5 y=0\n");
}

TEST(SpecifyPathDelayFromSource, LiteralPathDelaysCountTheModuleUnit) {
  SimFixture f;
  EXPECT_EQ(PreprocessAndCapture(BufferWithPathDelay("", "3"), f),
            "t=3 y=0\nt=13 y=1\nt=23 y=0\n");
  SimFixture g;
  EXPECT_EQ(PreprocessAndCapture(BufferWithPathDelay("", "2.5"), g),
            "t=2.5 y=0\nt=12.5 y=1\nt=22.5 y=0\n");
}

TEST(SpecifyPathDelayFromSource, PathDelayCountsItsOwnModulesUnit) {
  SimFixture f;
  EXPECT_EQ(PreprocessAndCapture("`timescale 1us / 1ns\n"
                                 "module slow_cell(input a, output y);\n"
                                 "  assign y = a;\n"
                                 "  specify\n"
                                 "    (a => y) = 2;\n"
                                 "  endspecify\n"
                                 "endmodule\n"
                                 "`timescale 1ns / 1ns\n"
                                 "module t;\n"
                                 "  logic a;\n"
                                 "  wire y;\n"
                                 "  slow_cell c(a, y);\n"
                                 "  always @(y) if ($time > 0)\n"
                                 "    $display(\"y=%b %0d\", y, $time);\n"
                                 "  initial #10 a = 1;\n"
                                 "endmodule\n",
                                 f),
            "y=1 2010\n");
}

TEST(PathTransitionDelayRun, OneValueTimesEveryTransition) {
  EXPECT_EQ(PathTransitionRun("11"),
            "110 111 110 11z 111 11z 110 11x 111 11x 110 11x 11z 11x \n");
}

TEST(PathTransitionDelayRun, TwoValuesTimeZTransitionsByRiseAndFall) {
  EXPECT_EQ(PathTransitionRun("(11, 12)"),
            "120 111 120 11z 111 12z 120 11x 111 12x 120 11x 12z 11x \n");
}

TEST(PathTransitionDelayRun, ThreeValuesTimeTransitionsToZByTheThird) {
  EXPECT_EQ(PathTransitionRun("(11, 12, 13)"),
            "120 111 120 13z 111 13z 120 11x 111 12x 120 11x 13z 11x \n");
}

TEST(PathTransitionDelayRun, SixValuesTimeEachZTransitionByItsOwnValue) {
  EXPECT_EQ(PathTransitionRun("(11, 12, 13, 14, 15, 16)"),
            "160 111 120 13z 141 15z 160 11x 141 12x 160 11x 15z 14x \n");
}

TEST(PathTransitionDelayRun, TwelveValuesTimeEachXTransitionByItsOwnValue) {
  EXPECT_EQ(
      PathTransitionRun("(11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22)"),
      "200 111 120 13z 141 15z 160 17x 181 19x 200 17x 21z 22x \n");
}

TEST(PathDelayModeRun, TripleInEachListPositionFollowsTheDelayMode) {
  EXPECT_EQ(BufferPathRun("", "", "(1:2:3, 4:5:6)", DelayMode::kMin),
            "40 11 40 \n");
  EXPECT_EQ(BufferPathRun("", "", "(1:2:3, 4:5:6)", DelayMode::kTyp),
            "50 21 50 \n");
  EXPECT_EQ(BufferPathRun("", "", "(1:2:3, 4:5:6)", DelayMode::kMax),
            "60 31 60 \n");
}

TEST(PathDelayModeRun, SpecparamTripleFollowsTheDelayMode) {
  std::string specparams = "    specparam lo = 1, mid = 2, hi = 3;\n";
  EXPECT_EQ(BufferPathRun("", specparams, "lo:mid:hi", DelayMode::kMin),
            "10 11 10 \n");
  EXPECT_EQ(BufferPathRun("", specparams, "lo:mid:hi", DelayMode::kMax),
            "30 31 30 \n");
}

TEST(PathDelayModeRun, SingleLiteralIsTheSameInEveryMode) {
  for (DelayMode mode : {DelayMode::kMin, DelayMode::kTyp, DelayMode::kMax}) {
    EXPECT_EQ(BufferPathRun("", "", "7", mode), "70 71 70 \n");
  }
}

TEST(PathDelayModeRun, SingleSpecparamIsTheSameInEveryMode) {
  for (DelayMode mode : {DelayMode::kMin, DelayMode::kTyp, DelayMode::kMax}) {
    EXPECT_EQ(BufferPathRun("", "    specparam tb = 7;\n", "tb", mode),
              "70 71 70 \n");
  }
}

TEST(PathDelayModeRun, NegativeExpressionDelaysByZero) {
  EXPECT_EQ(BufferPathRun("", "    specparam d = 2;\n", "(d - 5, 4)",
                          DelayMode::kTyp),
            "40 01 40 \n");
}

TEST(SpecifyPathDelayFromSource, ARealDelayOfZeroOrLessIsZero) {
  SimFixture f;
  const auto* decl = FirstPathDecl("    (a => b) = (-1.5, 2.0, 0.0);", f);
  ASSERT_NE(decl, nullptr);
  PathDelay pd = BuildPathDelayFromDecl(*decl, f.ctx, f.arena);
  EXPECT_EQ(pd.delays[0], 0u);
  EXPECT_EQ(pd.delays[1], 2u);
  EXPECT_EQ(pd.delays[2], 0u);
}

std::string ChangesOfAPathJoinedTo(const std::string& connection) {
  SimFixture f;
  std::string printed = RunCapture(
      "module m(input a, output [1:0] y);\n"
      "  assign y = {2{a}};\n"
      "  specify (a *> y) = (3, 7); endspecify\n"
      "endmodule\n"
      "module top;\n"
      "  reg a;\n"
      "  wire p, q;\n"
      "  wire [1:0] n;\n"
      "  wire [3:0] wide;\n"
      "  logic [1:0] v;\n"
      "  logic [3:0] w;\n"
      "  struct packed {logic [1:0] f; logic g;} s;\n"
      "  m u(.a(a), .y(" +
          connection +
          "));\n"
          "  always @(n or p or q or v or s or wide or w)\n"
          "    $display(\"%0t\", $time);\n"
          "  initial begin\n"
          "    a = 0;\n"
          "    #20 a = 1;\n"
          "    #20 a = 0;\n"
          "    #20;\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  return printed;
}

TEST(SpecifyPathDelayFromSource,
     AFallTakesItsDelayWhateverTheOutputIsJoinedTo) {
  for (const char* const kConnection :
       {"n", "v", "wide[2:1]", "w[2:1]", "{p, q}", "s.f", "{<<{v}}",
        "'{p, q}"}) {
    const std::string kPrinted = ChangesOfAPathJoinedTo(kConnection);
    EXPECT_TRUE(kPrinted.ends_with("23\n47\n"))
        << kConnection << " changed at:\n"
        << kPrinted;
  }
}

TEST(SpecifyPathDelayFromSource, AFallOfABitOfAnOutputVariableTakesItsDelay) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top(inout wire a, output logic [1:0] y);\n"
                       "  reg r = 0;\n"
                       "  assign a = r;\n"
                       "  assign y[1] = a;\n"
                       "  assign y[0] = 0;\n"
                       "  specify (a => y[1]) = (3, 7); endspecify\n"
                       "  always @(y) $display(\"%0t %b\", $time, y);\n"
                       "  initial begin\n"
                       "    #20 r = 1;\n"
                       "    #20 r = 0;\n"
                       "    #20;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 x0\n7 00\n23 10\n47 00\n");
}

}  // namespace
