#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_constraint_places.h"

using namespace delta;

namespace {

const char* const kAll = "16\n";
const char* const kFourSumTo40 =
    "o.q.size() == 4 && int'(o.q[0]) + o.q[1] + o.q[2] + o.q[3] == 40";
const char* const kSizeAndSum = "q.size == 4; q.sum() with (int'(item)) == 40;";

TEST(ArrayReductionCases, AQueueIsSizedBeforeItIsReduced) {
  EXPECT_EQ(Held(std::string("  rand bit [7:0] q[$];\n  constraint c { ") +
                     kSizeAndSum + " }\n",
                 kFourSumTo40),
            kAll);
}

TEST(ArrayReductionCases, AnInlineBlockSizesBeforeReducing) {
  EXPECT_EQ(HeldWith("  rand bit [7:0] q[];\n", kSizeAndSum, kFourSumTo40),
            kAll);
}

TEST(ArrayReductionCases, AReductionOnlyAnUnchosenSizeMeetsFails) {
  EXPECT_EQ(Fails("  rand bit [3:0] q[];\n"
                  "  constraint s { q.size inside {[1:2]}; }\n"
                  "  constraint c { q.sum() with (int'(item)) == 40; }\n"),
            kAll);
}

TEST(ArrayReductionCases, AnEmptyArraySumsToZero) {
  EXPECT_EQ(Held("  rand bit [3:0] q[];\n"
                 "  constraint s { q.size == 0; }\n"
                 "  constraint c { q.sum() with (int'(item)) == 0; }\n",
                 "o.q.size() == 0"),
            kAll);
  EXPECT_EQ(Fails("  rand bit [3:0] q[];\n"
                  "  constraint s { q.size == 0; }\n"
                  "  constraint c { q.sum() with (int'(item)) == 1; }\n"),
            kAll);
}

TEST(ArrayReductionCases, DISABLED_ASignedElementSumMayBeNegative) {
  EXPECT_EQ(Held("  rand byte a[3];\n"
                 "  constraint k { a.sum() == -6; }\n",
                 "byte'(o.a[0] + o.a[1] + o.a[2]) == -6"),
            kAll);
}

TEST(ArrayReductionCases, DISABLED_ASignedElementSumWrapsPast127) {
  EXPECT_EQ(Held("  rand byte a[2];\n"
                 "  constraint k { a[0] == 100; a[1] == 100; a.sum() < 0; }\n",
                 "o.a[0] == 100 && o.a[1] == 100"),
            kAll);
}

TEST(ArrayReductionCases, DISABLED_ASignedWithClauseOverUnsignedElements) {
  EXPECT_EQ(Held("  rand bit [7:0] a[2];\n"
                 "  constraint k { a[0] == 200; a[1] == 10; a.sum() with "
                 "(byte'(item)) == -46; }\n",
                 "o.a[0] == 200"),
            kAll);
}

TEST(ArrayReductionCases, DISABLED_AWithClauseNarrowerThanTheElement) {
  EXPECT_EQ(Held("  rand bit [7:0] a[2];\n"
                 "  constraint k { a[0] == 12; a[1] == 9; a.sum() with "
                 "(4'(item)) == 5; }\n",
                 "o.a[0] == 12"),
            kAll);
}

TEST(ArrayReductionCases, AndOrAndXorReduceFromSource) {
  EXPECT_EQ(Held("  rand bit [3:0] a[3];\n"
                 "  constraint k { a.and() == 4'hf; }\n",
                 "o.a[0] == 15 && o.a[1] == 15 && o.a[2] == 15"),
            kAll);
  EXPECT_EQ(Held("  rand bit [3:0] a[3];\n"
                 "  constraint k { a.or() == 0; }\n",
                 "o.a[0] == 0 && o.a[1] == 0 && o.a[2] == 0"),
            kAll);
  EXPECT_EQ(Held("  rand bit [3:0] a[3];\n"
                 "  constraint k { a[0] == 3; a[1] == 5; a.xor() == 4'hf; }\n",
                 "o.a[2] == 9"),
            kAll);
}

const char* const kAllFifteen = "o.a[0] == 15 && o.a[1] == 15 && o.a[2] == 15";
const char* const kSumTo45 = "a.sum() with (int'(item)) == 45;";

TEST(ArrayReductionCases, AQueueIsReduced) {
  EXPECT_EQ(Held(std::string("  rand bit [3:0] a[$];\n"
                             "  constraint c { a.size == 3; ") +
                     kSumTo45 + " }\n",
                 kAllFifteen),
            kAll);
}

TEST(ArrayReductionCases, AnAssociativeArrayIsReduced) {
  EXPECT_EQ(Held("  rand bit [3:0] a[int];\n"
                 "  constraint c { a.sum() with (int'(item)) == 30; }\n"
                 "  function new(); a[1] = 0; a[9] = 0; endfunction\n",
                 "o.a[1] == 15 && o.a[9] == 15"),
            kAll);
}

const char* const kGridAllFifteen =
    "o.m[0][0] == 15 && o.m[0][1] == 15 && o.m[1][0] == 15 && o.m[1][1] == "
    "15";

TEST(ArrayReductionCases, DISABLED_ATwoDimensionalArrayReducesThroughNesting) {
  EXPECT_EQ(Held("  rand bit [3:0] m[2][2];\n"
                 "  constraint k { m.sum() with (item.sum() with "
                 "(int'(item))) == 60; }\n",
                 kGridAllFifteen),
            kAll);
}

TEST(ArrayReductionCases, DISABLED_ARowIsReducedInsideAForeach) {
  EXPECT_EQ(Held("  rand bit [3:0] m[2][2];\n"
                 "  constraint k { foreach (m[i]) m[i].sum() with "
                 "(int'(item)) == 30; }\n",
                 kGridAllFifteen),
            kAll);
}

TEST(ArrayReductionCases, DISABLED_AWithClauseOverTheIndexIsReduced) {
  EXPECT_EQ(Held("  rand bit [3:0] a[3];\n"
                 "  constraint k { a.sum() with (int'(item.index)) == 3; "
                 "a[0] == 4; }\n",
                 "o.a[0] == 4"),
            kAll);
}

TEST(ArrayReductionCases, AWithClauseHoldingAConditionIsReduced) {
  EXPECT_EQ(Held("  rand bit [3:0] a[3];\n"
                 "  constraint k { a.sum() with (int'(item > 7)) == 3; }\n",
                 "o.a[0] > 7 && o.a[1] > 7 && o.a[2] > 7"),
            kAll);
}

TEST(ArrayReductionCases, AnInlineReductionHolds) {
  EXPECT_EQ(HeldWith("  rand bit [3:0] a[3];\n", kSumTo45, kAllFifteen), kAll);
}

TEST(ArrayReductionCases, AnOutOfBlockReductionHolds) {
  EXPECT_EQ(
      CountHeld(Tally("", "  rand bit [3:0] a[3];\n  constraint c;\n",
                      std::string("constraint C::c { ") + kSumTo45 + " }\n",
                      "o.randomize()", kAllFifteen)),
      kAll);
}

TEST(ArrayReductionCases, AScopeRandomizeReducesAStateArray) {
  EXPECT_EQ(HeldInScopeOf("  bit [3:0] st[3] = '{1, 2, 3};\n"
                          "  bit [3:0] x;\n",
                          "std::randomize(x) with { x == st.sum() with "
                          "(int'(item)); }",
                          "x == 6"),
            kAll);
}

TEST(ArrayReductionCases, DISABLED_AScopeRandomizeReducesTheArrayItDraws) {
  EXPECT_EQ(HeldInScopeOf("  bit [3:0] s[3];\n",
                          "std::randomize(s) with { s.sum() with (int'(item)) "
                          "== 45; }",
                          "s[0] == 15 && s[1] == 15 && s[2] == 15"),
            kAll);
}

TEST(ArrayReductionCases, AnIndexNamedBesideTheDefaultIteratorIsReduced) {
  EXPECT_EQ(Held("  rand bit [7:0] a[3];\n"
                 "  constraint k { a.sum(, i) with (int'(item)) == 40; }\n",
                 "int'(o.a[0]) + o.a[1] + o.a[2] == 40"),
            kAll);
}

TEST(ArrayReductionCases, AMethodOfAReductionsNameIsCalled) {
  EXPECT_EQ(Held("  rand bit [3:0] x, y;\n"
                 "  function int sum(int k); return k + 4; endfunction\n"
                 "  constraint k { x + y == this.sum(3); }\n",
                 "int'(o.x) + o.y == 7"),
            kAll);
}

TEST(ArrayReductionCases, AReductionIsRelatedFromEitherSide) {
  EXPECT_EQ(Held("  rand bit [7:0] A[3], B[3], E[3], x;\n"
                 "  constraint c { foreach (B[i]) B[i] inside {[1:9]};\n"
                 "    12 > A.sum(); B.sum() == x + 1; E.sum() & 1; }\n",
                 "8'(o.A[0] + o.A[1] + o.A[2]) < 12 && "
                 "int'(o.B[0]) + o.B[1] + o.B[2] == o.x + 1 && "
                 "((o.E[0] + o.E[1] + o.E[2]) & 1) == 1"),
            kAll);
}

TEST(ArrayReductionCases, AWideUnsignedSumWrapsToItsTarget) {
  EXPECT_EQ(Held("  rand bit [31:0] a[2];\n"
                 "  constraint k { a.sum() == 40; }\n",
                 "o.a[0] + o.a[1] == 40"),
            kAll);
  EXPECT_EQ(Held("  rand bit [31:0] a[3];\n"
                 "  constraint k { a.sum() > 32'hFFFF_FF00; }\n",
                 "o.a[0] + o.a[1] + o.a[2] > 32'hFFFF_FF00"),
            kAll);
  EXPECT_EQ(Held("  rand bit [63:0] a[2];\n"
                 "  constraint k { a.sum() == 64'h1_0000_0000; }\n",
                 "o.a[0] + o.a[1] == 64'h1_0000_0000"),
            kAll);
}

TEST(ArrayReductionCases, AnElementSwitchedOffKeepsItsShareOfTheSum) {
  EXPECT_EQ(CountHeld("class C;\n"
                      "  rand bit [7:0] a[2];\n"
                      "  constraint k { a.sum() == 40; }\n"
                      "endclass\n"
                      "module t;\n"
                      "  int held = 0;\n"
                      "  initial begin\n"
                      "    static C o = new;\n"
                      "    o.a[0] = 7;\n"
                      "    o.a[0].rand_mode(0);\n"
                      "    repeat (16)\n"
                      "      if (o.randomize() && o.a[0] == 7 && o.a[1] == 33) "
                      "held++;\n"
                      "    $display(\"%0d\", held);\n"
                      "  end\n"
                      "endmodule\n"),
            kAll);
}

TEST(ArrayReductionCases, ASizeNoValueMeetsFails) {
  EXPECT_EQ(Fails("  rand bit [3:0] a[];\n"
                  "  constraint k { a.size() % 7 == 8; a.size() < 5; }\n"),
            kAll);
}

TEST(ArrayReductionCases, AMethodThatReducesNoRandomArrayIsRead) {
  EXPECT_EQ(Held("  rand bit [3:0] x, y;\n"
                 "  int s[3] = '{1, 2, 3};\n"
                 "  int q[$] = '{4, 5, 6};\n"
                 "  constraint c { x + 1 == this.s.sum(); y + 1 == q.size(); "
                 "}\n",
                 "o.x == 5 && o.y == 2"),
            "16\n");
}

TEST(ArrayReductionCases, AnUnsignedWithClauseIsReduced) {
  EXPECT_EQ(Held("  rand bit [7:0] a[2], z;\n"
                 "  constraint c { a.sum() with (item) == 20; z == 3; }\n",
                 "8'(o.a[0] + o.a[1]) == 20 && o.z == 3"),
            "16\n");
}

TEST(ArrayReductionCases, ASumItsElementsCannotReachFails) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  class Out;\n"
                       "    rand bit [3:0] a[3];\n"
                       "    constraint c { a.sum() == 46; }\n"
                       "  endclass\n"
                       "  class In;\n"
                       "    rand bit [3:0] a[3];\n"
                       "    constraint c { a.sum() == 12; }\n"
                       "  endclass\n"
                       "  Out o = new;\n"
                       "  In i = new;\n"
                       "  int ok;\n"
                       "  bit [3:0] total;\n"
                       "  initial begin\n"
                       "    $display(\"%0d\", o.randomize());\n"
                       "    ok = i.randomize();\n"
                       "    total = i.a[0] + i.a[1] + i.a[2];\n"
                       "    $display(\"%0d %0d\", ok, total == 12);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n1 1\n");
}

}  // namespace
