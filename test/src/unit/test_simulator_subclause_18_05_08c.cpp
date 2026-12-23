#include <gtest/gtest.h>

#include <string>

#include "helpers_constraint_places.h"

using namespace delta;

namespace {

const char* const kAll = "16\n";
const char* const kLeaf = "class A; rand bit [3:0] v; endclass\n";
const char* const kPinnedLeaf =
    "class A; rand bit [3:0] v; constraint bad { v == 3; } endclass\n";

TEST(GlobalConstraintCases, AnOutOfBlockGlobalConstraintHolds) {
  EXPECT_EQ(CountHeld(Tally(kLeaf,
                            "  rand A a = new;\n"
                            "  int c = 5;\n"
                            "  constraint k;\n",
                            "constraint C::k { a.v > c; }\n", "o.randomize()",
                            "o.a.v > 5")),
            kAll);
}

TEST(GlobalConstraintCases, AnInlineGlobalConstraintHolds) {
  EXPECT_EQ(CountHeld(Tally(kLeaf,
                            "  rand A a = new;\n"
                            "  int c = 5;\n",
                            "", "o.randomize() with { a.v == c + 1; }",
                            "o.a.v == 6")),
            kAll);
}

TEST(GlobalConstraintCases, AnObjectUnderANonRandHandleIsLeftOut) {
  EXPECT_EQ(CountHeld(Tally(kPinnedLeaf,
                            "  A a = new;\n"
                            "  rand bit [3:0] x;\n"
                            "  constraint g { x == a.v; }\n"
                            "  function new(); a.v = 9; endfunction\n",
                            "", "o.randomize()", "o.a.v == 9 && o.x == 9")),
            kAll);
}

TEST(GlobalConstraintCases, AnObjectUnderARandHandleIsSolved) {
  EXPECT_EQ(CountHeld(Tally(kPinnedLeaf,
                            "  rand A a = new;\n"
                            "  function new(); a.v = 9; endfunction\n",
                            "", "o.randomize()", "o.a.v == 3")),
            kAll);
}

TEST(GlobalConstraintCases, AMemberObjectsEnabledConstraintConflicts) {
  EXPECT_EQ(CountHeld(Tally(kPinnedLeaf,
                            "  rand A a = new;\n"
                            "  constraint c { a.v != 3; }\n",
                            "", "o.randomize() == 0", "1")),
            kAll);
}

std::string ModeRun(const char* c_items, const char* mode_call,
                    const char* check) {
  return CountHeld(std::string(kPinnedLeaf) + "class C; rand A a = new; " +
                   c_items +
                   " endclass\n"
                   "module t;\n"
                   "  int n, held = 0;\n"
                   "  initial begin\n"
                   "    static C o = new;\n"
                   "    o.a.v = 9;\n" +
                   mode_call +
                   "    for (n = 0; n < 16; n++)\n"
                   "      if (o.randomize() && (" +
                   check +
                   ")) held++;\n"
                   "    $display(\"%0d\", held);\n"
                   "  end\n"
                   "endmodule\n");
}

TEST(GlobalConstraintCases, AMemberObjectsDisabledConstraintIsNotApplied) {
  EXPECT_EQ(ModeRun("constraint c { a.v != 3; }",
                    "    o.a.bad.constraint_mode(0);\n", "o.a.v != 3"),
            kAll);
}

TEST(GlobalConstraintCases, AHandleTurnedOffByRandModeLeavesItsObjectOut) {
  EXPECT_EQ(ModeRun("", "    o.a.rand_mode(0);\n", "o.a.v == 9"), kAll);
}

TEST(GlobalConstraintCases, AHandleLeftOnSolvesItsObject) {
  EXPECT_EQ(ModeRun("", "", "o.a.v == 9"), "0\n");
}

TEST(GlobalConstraintCases, AnotherObjectsVariableIsHeldInASet) {
  EXPECT_EQ(CountHeld(Tally(
                "class A; rand bit [3:0] v, u; rand bit [1:0] w, s; endclass\n",
                "  rand A a = new;\n"
                "  rand bit [1:0] x;\n"
                "  constraint c { a.v inside {3, [5:6]}; a.w inside {x, 2};\n"
                "    a.u inside {[12:$]}; (a.s ^ x) inside {1, 2}; }\n",
                "", "o.randomize()",
                "(o.a.v == 3 || o.a.v == 5 || o.a.v == 6) && "
                "(o.a.w == o.x || o.a.w == 2) && o.a.u >= 12 && "
                "((o.a.s ^ o.x) == 1 || (o.a.s ^ o.x) == 2)")),
            kAll);
}

TEST(GlobalConstraintCases, AnotherObjectsVariableMayStandOnTheRight) {
  EXPECT_EQ(CountHeld(Tally(
                "class A; rand bit [3:0] v, w, s; endclass\n",
                "  rand A a = new;\n"
                "  rand bit [3:0] x;\n"
                "  constraint c { 5 < a.v; x + 1 < a.s; a.w inside {2, 3}; }\n",
                "", "o.randomize()",
                "o.a.v > 5 && o.a.s > o.x + 1 && "
                "(o.a.w == 2 || o.a.w == 3)")),
            kAll);
}

TEST(GlobalConstraintCases, TwoObjectsVariablesAreRelatedInEveryWay) {
  EXPECT_EQ(
      CountHeld(Tally("class A; rand bit [3:0] v, w, u, s; endclass\n",
                      "  rand A a = new;\n"
                      "  rand bit [3:0] x, y;\n"
                      "  constraint c { a.v != x; a.u & y; a.w == (a.w & x);\n"
                      "    x + 1 < a.s; }\n",
                      "", "o.randomize()",
                      "o.a.v != o.x && (o.a.u & o.y) != 0 && "
                      "o.a.w == (o.a.w & o.x) && o.x + 1 < o.a.s")),
      kAll);
}

TEST(GlobalConstraintCases, ASumOnEachSideRelatesTwoObjects) {
  EXPECT_EQ(CountHeld(Tally(kLeaf,
                            "  rand A a = new;\n"
                            "  rand bit [3:0] y;\n"
                            "  constraint c { a.v + 1 == y + 2; }\n",
                            "", "o.randomize()", "o.a.v + 1 == o.y + 2")),
            kAll);
}

TEST(GlobalConstraintCases, TheOtherObjectsVariableMayBeUsedInAnyOperand) {
  EXPECT_EQ(
      CountHeld(Tally(
          "class A;\n"
          "  rand bit [3:0] v, w, s, t, q;\n"
          "  rand bit [1:0] u;\n"
          "  rand bit b, d;\n"
          "  int n = 7;\n"
          "endclass\n",
          "  rand A a = new;\n"
          "  rand bit [3:0] x, y, z;\n"
          "  bit [3:0] k = 5;\n"
          "  int i = 2;\n"
          "  constraint c { a.v == 1 + x; a.u == y[1:0]; a.b == y[i];\n"
          "    a.s[0] == a.d; a.w == $countones(z);\n"
          "    a.t >= $countones(k); a.q == a.n; }\n",
          "", "o.randomize()",
          "o.a.v == 1 + o.x && o.a.u == o.y[1:0] && o.a.b == o.y[2] && "
          "o.a.s[0] == o.a.d && o.a.w == $countones(o.z) && o.a.t >= 2 && "
          "o.a.q == 7")),
      kAll);
}

TEST(GlobalConstraintCases, AnImplicationReachesAnotherObject) {
  EXPECT_EQ(CountHeld(Tally(
                "class A;\n"
                "  rand bit [3:0] v, w, r;\n"
                "  rand bit g;\n"
                "  rand byte s;\n"
                "endclass\n",
                "  rand A a = new;\n"
                "  rand bit b;\n"
                "  rand bit [3:0] x, y, z;\n"
                "  rand byte t;\n"
                "  constraint c { b == 1; b -> a.v inside {3, 4};\n"
                "    b -> a.w + x != 7; a.g; a.s == t - 1; y + 1 == a.r;\n"
                "    z >= $countones(a.w); }\n",
                "", "o.randomize()",
                "(o.a.v == 3 || o.a.v == 4) && o.a.w + o.x != 7 && o.a.g && "
                "o.a.s == o.t - 1 && o.y + 1 == o.a.r && "
                "o.z >= $countones(o.a.w)")),
            kAll);
}

TEST(GlobalConstraintCases, AnotherScopesVariableIsRead) {
  EXPECT_EQ(
      CountHeld(Tally("package p;\n"
                      "  typedef struct { int n = 7; } d_t;\n"
                      "  d_t pv;\n"
                      "endpackage\n"
                      "class M; int w = 1; endclass\n"
                      "class A; rand bit [3:0] v, q; endclass\n",
                      "  rand A a = new;\n"
                      "  M m = new;\n"
                      "  rand bit [3:0] x;\n"
                      "  constraint c { a.v == m.w + x; a.q == p::pv.n; }\n",
                      "", "o.randomize()", "o.a.v == 1 + o.x && o.a.q == 7")),
      kAll);
}

TEST(GlobalConstraintCases, ASoftImplicationReachesAnotherObject) {
  EXPECT_EQ(CountHeld(Tally(kLeaf,
                            "  rand A a = new;\n"
                            "  rand bit b;\n"
                            "  constraint c { b == 1; soft b -> a.v == 3; }\n",
                            "", "o.randomize()", "o.a.v == 3")),
            kAll);
}

TEST(GlobalConstraintCases, ObjectsThatHoldEachOtherAreSolvedOnce) {
  EXPECT_EQ(
      CountHeld(Tally("class N;\n"
                      "  rand N next;\n"
                      "  rand bit [3:0] v;\n"
                      "  constraint s { soft v == 3; }\n"
                      "endclass\n",
                      "  rand N a = new, b = new;\n"
                      "  function new(); a.next = b; b.next = a; endfunction\n",
                      "", "o.randomize()", "o.a.v == 3 && o.b.v == 3")),
      kAll);
}

}  // namespace
