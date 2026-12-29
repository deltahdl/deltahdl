#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_simulator.h"
#include "helpers_constraint_places.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

std::string Design(const std::string& constraint, int draws) {
  return "class C;\n"
         "  rand int x;\n"
         "  constraint c { " +
         constraint +
         " }\n"
         "endclass\n"
         "module t;\n"
         "  int n100, n101, n102, n103, n200, n300, other;\n"
         "  initial begin\n"
         "    static C o = new;\n"
         "    repeat (" +
         std::to_string(draws) +
         ") begin\n"
         "      void'(o.randomize());\n"
         "      case (o.x)\n"
         "        100: n100++;\n"
         "        101: n101++;\n"
         "        102: n102++;\n"
         "        103: n103++;\n"
         "        200: n200++;\n"
         "        300: n300++;\n"
         "        default: other++;\n"
         "      endcase\n"
         "    end\n"
         "  end\n"
         "endmodule\n";
}

TEST(DistributionRun, ARangesWeightAppliesToItWholeUnderAnotherConstraint) {
  const std::string kSrc =
      Design("x > 101; x dist {[100:102] := 1, 103 := 1};", 400);
  EXPECT_EQ(RunAndGet(kSrc, "n100"), uint64_t{0});
  EXPECT_EQ(RunAndGet(kSrc, "n101"), uint64_t{0});
  EXPECT_EQ(RunAndGet(kSrc, "other"), uint64_t{0});
  EXPECT_GT(RunAndGet(kSrc, "n102"), 2 * RunAndGet(kSrc, "n103"));
}

TEST(DistributionRun, AWholeRangeWeightSurvivesAnotherConstraintToo) {
  const std::string kSrc =
      Design("x > 101; x dist {[100:102] :/ 3, 103 := 1};", 400);
  EXPECT_EQ(RunAndGet(kSrc, "n100"), uint64_t{0});
  EXPECT_EQ(RunAndGet(kSrc, "n101"), uint64_t{0});
  EXPECT_GT(RunAndGet(kSrc, "n102"), 2 * RunAndGet(kSrc, "n103"));
}

TEST(DistributionRun, AnExcludedValueLeavesTheOthersAtTheirWeights) {
  const std::string kSrc =
      Design("x != 200; x dist {100 := 1, 200 := 2, 300 := 5};", 256);
  EXPECT_EQ(RunAndGet(kSrc, "n200"), uint64_t{0});
  EXPECT_EQ(RunAndGet(kSrc, "other"), uint64_t{0});
  EXPECT_GT(RunAndGet(kSrc, "n100"), uint64_t{0});
  EXPECT_GT(RunAndGet(kSrc, "n300"), 2 * RunAndGet(kSrc, "n100"));
}

TEST(DistributionRun, ARealDistributionMixesRealAndIntegralItems) {
  SimFixture f;
  std::string out = RunCapture(
      "class M;\n"
      "  rand real a;\n"
      "  constraint c {\n"
      "    a dist { -100 := 5, [0.70:1.43] :/ 1, [3.30 +%- 1.0] :/ 13,\n"
      "             [1.43:3.65] :/ 1 };\n"
      "  }\n"
      "endclass\n"
      "module t;\n"
      "  int stated = 0, near = 0, rest = 0, other = 0;\n"
      "  initial begin\n"
      "    static M m = new;\n"
      "    repeat (200) begin\n"
      "      void'(m.randomize());\n"
      "      if (m.a == -100.0) stated++;\n"
      "      else if (m.a >= 3.267 && m.a <= 3.333) near++;\n"
      "      else if (m.a >= 0.70 && m.a <= 3.65) rest++;\n"
      "      else other++;\n"
      "    end\n"
      "    $display(\"%0d %0d\", other == 0 && stated > 0 && rest > 0,\n"
      "             near > stated + rest);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1\n");
}

TEST(DistributionRun, ARealRangeKeepsItsWeightUnderABound) {
  SimFixture f;
  std::string out = RunCapture(
      "class M;\n"
      "  rand real a;\n"
      "  constraint c { a < 1.0; a dist { [0.5:1.5] :/ 3, 0.25 := 1 }; }\n"
      "endclass\n"
      "module t;\n"
      "  int low = 0, quarter = 0, other = 0;\n"
      "  initial begin\n"
      "    static M m = new;\n"
      "    repeat (200) begin\n"
      "      void'(m.randomize());\n"
      "      if (m.a >= 0.5 && m.a < 1.0) low++;\n"
      "      else if (m.a == 0.25) quarter++;\n"
      "      else other++;\n"
      "    end\n"
      "    $display(\"%0d %0d %0d\", other, quarter > 0, low > 2 * quarter);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0 1 1\n");
}

TEST(SetMembershipRun, AnArrayOperandContributesItsElements) {
  const std::string kSrc =
      "class C;\n"
      "  rand bit [7:0] x;\n"
      "  bit [7:0] allowed[4] = '{11, 22, 33, 44};\n"
      "  constraint c { x inside {allowed}; }\n"
      "endclass\n"
      "module t;\n"
      "  int bad = 0;\n"
      "  bit [3:0] seen = 0;\n"
      "  initial begin\n"
      "    static C c = new;\n"
      "    repeat (80) begin\n"
      "      if (c.randomize() != 1) bad++;\n"
      "      case (c.x)\n"
      "        11: seen[0] = 1; 22: seen[1] = 1;\n"
      "        33: seen[2] = 1; 44: seen[3] = 1;\n"
      "        default: bad++;\n"
      "      endcase\n"
      "    end\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "bad"), uint64_t{0});
  EXPECT_EQ(RunAndGet(kSrc, "seen"), uint64_t{15});
}

TEST(SetMembershipRun, ARealInsideARealRangeIsDrawnWithinIt) {
  const std::string kSrc =
      "class C;\n"
      "  rand real a;\n"
      "  rand real b;\n"
      "  constraint ca { a dist { -100.0 := 5, [0.70:1.43] :/ 1 }; }\n"
      "  constraint cb { b inside {[3.30:3.65]}; }\n"
      "endclass\n"
      "module t;\n"
      "  int bad = 0;\n"
      "  initial begin\n"
      "    static C c = new;\n"
      "    repeat (50) begin\n"
      "      if (c.randomize() != 1) bad++;\n"
      "      if (!(c.a == -100.0 || (c.a >= 0.70 && c.a <= 1.43))) bad++;\n"
      "      if (!(c.b >= 3.30 && c.b <= 3.65)) bad++;\n"
      "    end\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "bad"), uint64_t{0});
}

TEST(SetMembershipRun, ARealInsideASetOfValuesAndRangesTakesOne) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; rand real b; constraint c { b inside {1.5, 2.5, [3.0:3.5]}; }\n"
      "endclass\n"
      "module t;\n"
      "  int bad = 0, ones = 0, twos = 0, ranged = 0;\n"
      "  initial begin\n"
      "    static C c = new;\n"
      "    repeat (60) begin\n"
      "      if (c.randomize() != 1) bad++;\n"
      "      if (c.b == 1.5) ones++;\n"
      "      else if (c.b == 2.5) twos++;\n"
      "      else if (c.b >= 3.0 && c.b <= 3.5) ranged++;\n"
      "      else bad++;\n"
      "    end\n"
      "    $display(\"%0d %0d\", bad, ones > 0 && twos > 0 && ranged > 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0 1\n");
}

TEST(SetMembershipRun, ARealInsideAToleranceRangeIsDrawnWithinIt) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "  rand real b;\n"
      "  constraint c { b inside {[2.0 +/- 0.25], [10.0 +%- 5.0]}; }\n"
      "endclass\n"
      "module t;\n"
      "  int bad = 0;\n"
      "  initial begin\n"
      "    static C c = new;\n"
      "    repeat (40) begin\n"
      "      if (c.randomize() != 1) bad++;\n"
      "      if (!((c.b >= 1.75 && c.b <= 2.25) ||\n"
      "            (c.b >= 9.5 && c.b <= 10.5))) bad++;\n"
      "    end\n"
      "    $display(\"%0d\", bad);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0\n");
}

TEST(DistributionRun, AWeightIsItsWholeUnsignedValue) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "  rand bit [1:0] x, y, z, w;\n"
      "  constraint cx { x dist { 1 := 64'h1_0000_0000, 2 := 1 }; }\n"
      "  constraint cy { y dist { 1 := 65'h1_0000_0000_0000_0000, 2 := 1 }; }\n"
      "  constraint cz { z dist { 1 := 65'd0, 2 := 65'd3 }; }\n"
      "  constraint cw { w dist { [0:2] := 64'hffff_ffff_ffff_ffff, 3 := 1 }; "
      "}\n"
      "endclass\n"
      "module t;\n"
      "  int xs = 0, ys = 0, zs = 0, ws = 0;\n"
      "  initial begin\n"
      "    static C c = new;\n"
      "    repeat (20) begin\n"
      "      void'(c.randomize());\n"
      "      if (c.x == 1) xs++;\n"
      "      if (c.y == 1) ys++;\n"
      "      if (c.z == 2) zs++;\n"
      "      if (c.w != 3) ws++;\n"
      "    end\n"
      "    $display(\"%0d %0d %0d %0d\", xs, ys, zs, ws);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "20 20 20 20\n");
}

TEST(DistributionRun, ARealDrawKeepsToTheValuesItsItemsWeigh) {
  SimFixture f;
  std::string out = RunCapture(
      "class M;\n"
      "  rand real a, b, c, d, e;\n"
      "  constraint ka { a >= 0.0; a <= 4.0;\n"
      "    a dist { [1.0:3.0] :/ 0, 3.5 := 0, default :/ 1 }; }\n"
      "  constraint kb { b == 3.0; b dist { 1.0 := 0, default :/ 1 }; }\n"
      "  constraint kc { c >= 0.0; c <= 1.0;\n"
      "    c dist { [0.0:1.0] :/ 1, default :/ 64'hffff_ffff_ffff_fffe }; }\n"
      "  constraint kd { d dist { [2.5:2.5] :/ 1 }; }\n"
      "  constraint ke { e > 1.0; e < 4.0;\n"
      "    e dist { 0.25 := 64'hffff_ffff_ffff_fffe, 2.0 := 1 }; }\n"
      "endclass\n"
      "module t;\n"
      "  int bad = 0;\n"
      "  initial begin\n"
      "    static M m = new;\n"
      "    repeat (100) begin\n"
      "      if (m.randomize() != 1) bad++;\n"
      "      if (!((m.a >= 0.0 && m.a < 1.0) ||\n"
      "            (m.a > 3.0 && m.a <= 4.0)) || m.a == 3.5) bad++;\n"
      "      if (m.b != 3.0 || m.d != 2.5 || m.e != 2.0) bad++;\n"
      "      if (!(m.c >= 0.0 && m.c <= 1.0)) bad++;\n"
      "    end\n"
      "    $display(\"%0d\", bad);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0\n");
}

TEST(SetMembershipRun, ARealIsHeldToEveryFormOfSet) {
  EXPECT_EQ(Held("  rand real a, b, c, d, m, lo, hi;\n"
                 "  real arr[2];\n"
                 "  constraint k { a inside {2.5}; b inside {arr[0]};\n"
                 "    c inside {[5.0 +/- 1.0]}; d inside {[20.0 +%- 10.0]};\n"
                 "    m inside {arr[1], 7.5}; lo inside {[$:-1.0]};\n"
                 "    hi inside {[1.0:$]}; }\n"
                 "  function new(); arr[0] = 3.25; arr[1] = 1.5; endfunction\n",
                 "o.a == 2.5 && o.b == 3.25 && o.c >= 4.0 && o.c <= 6.0 && "
                 "o.d >= 18.0 && o.d <= 22.0 && (o.m == 1.5 || o.m == 7.5) && "
                 "o.lo <= -1.0 && o.hi >= 1.0"),
            "16\n");
}

TEST(SetMembershipRun, AnIntegerIsHeldToEveryFormOfSet) {
  EXPECT_EQ(Held("  int neg[2] = '{-3, -5};\n"
                 "  bit [3:0] k[2] = '{4, 11};\n"
                 "  rand int s;\n"
                 "  rand bit [3:0] a, b, d, e, g, h;\n"
                 "  rand bit [16:0] w;\n"
                 "  constraint c { s inside {neg}; a inside {k[1], 9};\n"
                 "    b inside {[10 +/- 2]}; d inside {[10 +%- 20]};\n"
                 "    e inside {[$:2]}; g inside {[12:$]};\n"
                 "    h inside {[9:3], 4}; w inside {[0:70000]}; }\n",
                 "(o.s == -3 || o.s == -5) && (o.a == 11 || o.a == 9) && "
                 "o.b >= 8 && o.b <= 12 && o.d >= 8 && o.d <= 12 && "
                 "o.e <= 2 && o.g >= 12 && o.h == 4 && o.w <= 70000"),
            "16\n");
}

TEST(RealSetCases, ASetInAConsequentHolds) {
  const std::string kSet = "(g == 1) -> r inside {2.5, 3.5};";
  const std::string kTaken = "(o.r == 2.5 || o.r == 3.5)";
  EXPECT_EQ(
      Held("rand real r; bit g = 1; constraint k { " + kSet + " }\n", kTaken),
      "16\n");
  EXPECT_EQ(Held("rand real r; rand bit g;\n"
                 "constraint k { " +
                     kSet + " g == 1; }\n",
                 "o.g == 1 && " + kTaken),
            "16\n");
  EXPECT_EQ(Held("rand real r; rand bit g; constraint k { " + kSet + " }\n",
                 "o.g == 0 || " + kTaken),
            "16\n");
  EXPECT_EQ(Held("rand real r; rand bit [3:0] n; bit g = 1;\n"
                 "constraint k { g -> { r inside {2.5, 3.5}; n > 2; } }\n",
                 kTaken + " && o.n > 2"),
            "16\n");
  EXPECT_EQ(HeldWith("rand real r; bit g = 1;\n", kSet, kTaken), "16\n");
  EXPECT_EQ(HeldInScopeOf("real r; bit g = 1;\n",
                          "std::randomize(r) with { " + kSet + " }",
                          "r == 2.5 || r == 3.5"),
            "16\n");
}

TEST(RealSetCases, ASetInEachBranchOfAnIfHolds) {
  const std::string kSets = "if (g) r inside {2.5}; else r inside {3.5};";
  const std::string kTaken = "o.r == (o.g ? 2.5 : 3.5)";
  EXPECT_EQ(Held("rand real r; bit g = 1; constraint k { " + kSets + " }\n",
                 "o.r == 2.5"),
            "16\n");
  EXPECT_EQ(Held("rand real r; bit g = 0; constraint k { " + kSets + " }\n",
                 "o.r == 3.5"),
            "16\n");
  EXPECT_EQ(
      Held("rand real r; rand bit g; constraint k { " + kSets + " }\n", kTaken),
      "16\n");
  EXPECT_EQ(HeldWith("rand real r; rand bit g;\n", kSets, kTaken), "16\n");
  EXPECT_EQ(HeldInScopeOf("real r; bit g;\n",
                          "std::randomize(r, g) with { " + kSets + " }",
                          "r == (g ? 2.5 : 3.5)"),
            "16\n");
}

TEST(RealSetCases, ASetBesideAnotherConditionHolds) {
  const std::string kVars = "rand real r; rand bit [3:0] n;\n";
  const std::string kBoth = "r inside {2.5, 3.5} && n > 2;";
  const std::string kTaken = "(o.r == 2.5 || o.r == 3.5) && o.n > 2";
  EXPECT_EQ(Held(kVars + "constraint k { " + kBoth + " }\n", kTaken), "16\n");
  EXPECT_EQ(
      Held(kVars + "constraint k { n > 2 && r inside {2.5, 3.5}; }\n", kTaken),
      "16\n");
  EXPECT_EQ(HeldWith(kVars, kBoth, kTaken), "16\n");
  EXPECT_EQ(HeldInScopeOf("real r; bit [3:0] m;\n",
                          "std::randomize(r, m) with {\n"
                          "  r inside {2.5, 3.5} && m > 2; }",
                          "(r == 2.5 || r == 3.5) && m > 2"),
            "16\n");
}

TEST(RealSetCases, AnInlineSetHolds) {
  const std::string kSet = "r inside {2.5, 3.5};";
  EXPECT_EQ(HeldWith("rand real r;\n", kSet, "o.r == 2.5 || o.r == 3.5"),
            "16\n");
  EXPECT_EQ(HeldWith("rand real r; constraint k { r inside {1.5, 2.5}; }\n",
                     kSet, "o.r == 2.5"),
            "16\n");
}

TEST(RealSetCases, AnInactiveRealIsJudgedByItsValue) {
  for (const char* set :
       {"r inside {2.5, 3.5};", "(g == 1) -> r inside {2.5, 3.5};"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture("class C;\n"
                         "  rand real r;\n"
                         "  rand bit [3:0] n;\n"
                         "  bit g = 1;\n"
                         "  constraint k { " +
                             std::string(set) +
                             " }\n"
                             "endclass\n"
                             "module t;\n"
                             "  int ok;\n"
                             "  initial begin\n"
                             "    static C o = new;\n"
                             "    o.r.rand_mode(0);\n"
                             "    o.r = 9.5;\n"
                             "    ok = o.randomize();\n"
                             "    $display(\"%0d %0.1f\", ok, o.r);\n"
                             "    o.r = 2.5;\n"
                             "    ok = o.randomize();\n"
                             "    $display(\"%0d %0.1f\", ok, o.r);\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "0 9.5\n1 2.5\n")
        << set;
  }
}

TEST(RealSetCases, ASoftSetGivesWayToAHardOne) {
  EXPECT_EQ(Held("rand real r; constraint k { soft r inside {1.5}; }\n",
                 "o.r == 1.5"),
            "16\n");
  EXPECT_EQ(Held("rand real r;\n"
                 "constraint k { soft r inside {1.5}; r inside {2.5}; }\n",
                 "o.r == 2.5"),
            "16\n");
  EXPECT_EQ(Held("rand real r;\n"
                 "constraint k { soft r inside {1.5, 2.5};\n"
                 "  r inside {2.5, 3.5}; }\n",
                 "o.r == 2.5"),
            "16\n");
  EXPECT_EQ(Held("rand real r;\n"
                 "constraint k { soft r inside {1.5}; soft r inside {3.5}; }\n",
                 "o.r == 3.5"),
            "16\n");
}

TEST(RealSetCases, ASoftSetInAConsequentHolds) {
  EXPECT_EQ(Held("rand real r; rand bit g;\n"
                 "constraint k { soft g -> r inside {2.5, 3.5}; g == 1; }\n",
                 "o.g == 1 && (o.r == 2.5 || o.r == 3.5)"),
            "16\n");
  EXPECT_EQ(Held("rand real r; rand bit g;\n"
                 "constraint k { soft g -> r inside {2.5}; r inside {1.5};\n"
                 "  g == 1; }\n",
                 "o.g == 1 && o.r == 1.5"),
            "16\n");
  EXPECT_EQ(Held("rand real r; rand bit [3:0] n;\n"
                 "constraint k { soft r inside {2.5, 3.5} && n > 2; }\n",
                 "(o.r == 2.5 || o.r == 3.5) && o.n > 2"),
            "16\n");
}

TEST(RealSetCases, EachElementOfAnArrayTakesAMember) {
  EXPECT_EQ(Held("rand real a[3];\n"
                 "constraint k { foreach (a[i]) a[i] inside {2.5, 3.5}; }\n",
                 "(o.a[0] == 2.5 || o.a[0] == 3.5) && "
                 "(o.a[1] == 2.5 || o.a[1] == 3.5) && "
                 "(o.a[2] == 2.5 || o.a[2] == 3.5)"),
            "16\n");
  EXPECT_EQ(Held("rand real a[3];\n"
                 "constraint k { foreach (a[i]) {\n"
                 "  (i == 1) -> a[i] inside {2.5};\n"
                 "  (i != 1) -> a[i] inside {3.5}; } }\n",
                 "o.a[0] == 3.5 && o.a[1] == 2.5 && o.a[2] == 3.5"),
            "16\n");
}

TEST(RealSetCases, EachElementOfADynamicArrayTakesAMember) {
  EXPECT_EQ(Held("rand real a[];\n"
                 "constraint n { a.size() == 3; }\n"
                 "constraint k { foreach (a[i]) a[i] inside {2.5, 3.5}; }\n",
                 "o.a.size() == 3 && (o.a[0] == 2.5 || o.a[0] == 3.5) && "
                 "(o.a[1] == 2.5 || o.a[1] == 3.5) && "
                 "(o.a[2] == 2.5 || o.a[2] == 3.5)"),
            "16\n");
  EXPECT_EQ(Held("rand real a[];\n"
                 "constraint k { foreach (a[i]) a[i] inside {2.5}; }\n"
                 "function new(); a = new[2]; endfunction\n",
                 "o.a.size() == 2 && o.a[0] == 2.5 && o.a[1] == 2.5"),
            "16\n");
}

TEST(RealSetCases, ASetHoldsUnderASolveOrder) {
  EXPECT_EQ(Held("rand real r; rand bit g;\n"
                 "constraint k { if (g) r inside {2.5};\n"
                 "  else r inside {3.5}; }\n"
                 "constraint o { solve g before r; }\n",
                 "o.r == (o.g ? 2.5 : 3.5)"),
            "16\n");
  EXPECT_EQ(Held("rand real r; rand bit g; rand bit [3:0] n, m;\n"
                 "constraint k { g -> r inside {2.5, 3.5}; g == 1; n > m; }\n"
                 "constraint o { solve n before m; }\n",
                 "(o.r == 2.5 || o.r == 3.5) && o.n > o.m"),
            "16\n");
}

TEST(RealSetCases, ASetHoldsWhereOnlyRealsAreOrdered) {
  EXPECT_EQ(Held("rand real q, r;\n"
                 "constraint k { (q > 1.0) -> r inside {2.5}; q > 1.0; }\n"
                 "constraint o { solve q before r; }\n",
                 "o.q > 1.0 && o.r == 2.5"),
            "16\n");
  EXPECT_EQ(Held("rand real q, r;\n"
                 "function real half(real x); return x / 2.0; endfunction\n"
                 "constraint k { q inside {20.0}; half(q) > r;\n"
                 "  (q > 1.0) -> r inside {2.5}; }\n",
                 "o.r == 2.5 && o.q == 20.0"),
            "16\n");
}

TEST(RealSetCases, ASetUnderACyclicConditionKeepsTheCycle) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  randc bit [1:0] n;\n"
                 "  rand real r;\n"
                 "  constraint k { n > 1 -> r inside {2.5, 3.5}; }\n"
                 "endclass\n"
                 "module t;\n"
                 "  bit [3:0] seen;\n"
                 "  int held, cycles;\n"
                 "  initial begin\n"
                 "    static C o = new;\n"
                 "    repeat (8) begin\n"
                 "      seen = 0;\n"
                 "      repeat (4) begin\n"
                 "        void'(o.randomize());\n"
                 "        seen[o.n] = 1;\n"
                 "        if (o.n > 1 && (o.r == 2.5 || o.r == 3.5)) held++;\n"
                 "      end\n"
                 "      if (seen == 4'b1111) cycles++;\n"
                 "    end\n"
                 "    $display(\"%0d %0d\", cycles, held);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "8 16\n");
}

}  // namespace
