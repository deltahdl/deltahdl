#include <gtest/gtest.h>

#include <format>
#include <string>

#include "fixture_simulator.h"
#include "helpers_constraint_places.h"

using namespace delta;

namespace {

const char* const kAll = "16\n";

TEST(ForeachElementForms, EachWayOfNamingAnElementOfATwoDimensionalArray) {
  EXPECT_EQ(Held("  rand bit [3:0] m[2][2];\n"
                 "  bit [3:0] lim[2] = '{6, 7};\n"
                 "  byte b[2] = '{2, 8};\n"
                 "  int k = 1;\n"
                 "  constraint c { foreach (m[i, j]) {\n"
                 "    m[i][j][3:2] == 2'b01; m[i][j][0] == 1;\n"
                 "    m[i][0] < lim[i]; m[i][k] != 5;\n"
                 "    m[i][1'b1] < byte'({>>{b with [1]}}); } }\n",
                 "o.m[0][0] == 5 && o.m[1][0] == 5 && "
                 "o.m[0][1] == 7 && o.m[1][1] == 7"),
            kAll);
}

TEST(ForeachElementForms, EachWayOfNamingAnElementOfAnAssociativeArray) {
  EXPECT_EQ(Held("  rand bit [3:0] a[int];\n"
                 "  bit [3:0] lim[8];\n"
                 "  byte b[2] = '{2, 8};\n"
                 "  int n = 7;\n"
                 "  constraint c { foreach (a[k]) {\n"
                 "    a[k][0] == 1; a[k] > 2; a[k] < lim[k];\n"
                 "    a[k] < byte'({>>{b with [1]}}); a[7] > 2; a[n] > 2; } }\n"
                 "  function new();\n"
                 "    a[2] = 3; a[7] = 3; lim[2] = 4; lim[7] = 6;\n"
                 "  endfunction\n",
                 "o.a[2] == 3 && (o.a[7] == 3 || o.a[7] == 5)"),
            kAll);
}

TEST(ForeachElementForms, ElementsOfOtherArraysAreRead) {
  EXPECT_EQ(CountHeld(Tally(
                "class N; bit [3:0] lim[2] = '{6, 7}; endclass\n",
                "  rand bit [3:0] a[2];\n"
                "  N n = new;\n"
                "  bit [3:0] m[2][2] = '{'{1, 2}, '{3, 4}};\n"
                "  byte b[2] = '{2, 9};\n"
                "  constraint c { foreach (a[i]) {\n"
                "    a[i] > m[i][0]; a[i] < n.lim[i];\n"
                "    a[i] < byte'({>>{b with [1]}}); a[32'd1] != 5; } }\n",
                "", "o.randomize()",
                "o.a[0] > 1 && o.a[0] < 6 && (o.a[1] == 4 || o.a[1] == 6)")),
            kAll);
}

TEST(ForeachElementForms, AStructuresMemberIsToldFromItsNeighbours) {
  EXPECT_EQ(CountHeld(Tally("int mlimits[2] = '{1, 2};\n",
                            "  typedef struct {\n"
                            "    rand bit [3:0] a[] = {0, 0};\n"
                            "    rand bit [3:0] ba[] = {0};\n"
                            "    rand bit [3:0] cc[] = {0};\n"
                            "  } s_t;\n"
                            "  rand s_t s;\n"
                            "  rand bit [3:0] x;\n"
                            "  constraint c { foreach (s.a[i]) s.a[i] > 5;\n"
                            "    foreach (mlimits[i]) x > mlimits[i]; }\n",
                            "", "o.randomize()",
                            "o.s.a[0] > 5 && o.s.a[1] > 5 && o.x > 2")),
            kAll);
}

TEST(ForeachElementForms, ASizedQueueIsIteratedAndSummed) {
  EXPECT_EQ(Held("  rand bit [3:0] q[$];\n"
                 "  constraint c { q.size() == 3; foreach (q[i]) q[i] > 2;\n"
                 "    q.sum() with (int'(item)) == 20; }\n",
                 "o.q.size() == 3 && o.q[0] > 2 && o.q[1] > 2 && "
                 "o.q[2] > 2 && o.q[0] + o.q[1] + o.q[2] == 20"),
            kAll);
}

TEST(ForeachElementForms, ACharacterIsNamedByAStateVariable) {
  EXPECT_EQ(Held("  string s = \"abc\";\n"
                 "  int k = 1;\n"
                 "  rand byte y;\n"
                 "  constraint c { foreach (s[i]) y == s[k]; }\n",
                 "o.y == 98"),
            kAll);
}

TEST(ForeachElementForms, EachOfTwoQueuesIteratesItsOwnElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  class C;\n"
                 "    rand bit [3:0] q[$], r[$];\n"
                 "    constraint first { foreach (q[i]) q[i] == i + 5; }\n"
                 "    constraint second { foreach (r[i]) r[i] == i + 9; }\n"
                 "  endclass\n"
                 "  C o = new;\n"
                 "  initial begin\n"
                 "    o.q = '{0, 0};\n"
                 "    o.r = '{0, 0, 0};\n"
                 "    $display(\"%0d\", o.randomize());\n"
                 "    $display(\"%0d %0d\", o.q[0], o.q[1]);\n"
                 "    $display(\"%0d %0d %0d\", o.r[0], o.r[1], o.r[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1\n5 6\n9 10 11\n");
}

const char* const kLikeNamedTypes =
    "package pk; int i = 6; endpackage\n"
    "typedef struct { int i, j; } s_t;\n"
    "typedef struct packed { bit [3:0] i, j; } w_t;\n"
    "typedef union tagged packed { bit [3:0] i, j; } u_t;\n"
    "class E; int x = 5; endclass\n"
    "class D; E i = new; int k = 2; endclass\n";

const char* const kLikeNamedMembers =
    "  D d = new;\n"
    "  s_t s = '{7, 4};\n"
    "  function int f(int i); return i + 1; endfunction\n"
    "  function int held(u_t v); return v.j; endfunction\n"
    "  rand bit [3:0] q[2];\n"
    "  rand bit [7:0] w[2];\n";

struct LikeNamedCase {
  const char* items;
  const char* check;
};

const LikeNamedCase kLikeNamed[] = {
    {"foreach (q[i]) (d.i.x == 5) -> q[i] == 3;", "o.q[0] == 3 && o.q[1] == 3"},
    {"foreach (q[k]) q[k] == d.k;", "o.q[0] == 2 && o.q[1] == 2"},
    {"foreach (q[i]) q[i] == s.i;", "o.q[0] == 7 && o.q[1] == 7"},
    {"foreach (q[i]) q[i] == pk::i;", "o.q[0] == 6 && o.q[1] == 6"},
    {"foreach (q[i]) q[i] == f(.i(i));", "o.q[0] == 1 && o.q[1] == 2"},
    {"foreach (w[i]) w[i] == w_t'{i: i, j: 5};",
     "o.w[0] == 8'h05 && o.w[1] == 8'h15"},
    {"foreach (q[j]) q[j] == held(tagged j 3);", "o.q[0] == 3 && o.q[1] == 3"},
    {"foreach (q[i]) q[i] == i;", "o.q[0] == 0 && o.q[1] == 1"},
};

TEST(ForeachMemberNames, AMemberNamedLikeTheLoopVariableKeepsItsName) {
  const std::string kBody = kLikeNamedMembers;
  for (const LikeNamedCase& given : kLikeNamed) {
    const std::string kItems = given.items;
    EXPECT_EQ(CountHeld(Tally(
                  kLikeNamedTypes,
                  std::format("{}  constraint c {{ {} }}\n", kBody, kItems), "",
                  "o.randomize()", given.check)),
              kAll)
        << kItems;
    EXPECT_EQ(CountHeld(Tally(kLikeNamedTypes, kBody + "  constraint c;\n",
                              "constraint C::c { " + kItems + " }\n",
                              "o.randomize()", given.check)),
              kAll)
        << kItems << " out of block";
    EXPECT_EQ(
        CountHeld(Tally(kLikeNamedTypes, kBody, "",
                        "o.randomize() with { " + kItems + " }", given.check)),
        kAll)
        << kItems << " inline";
  }
}

TEST(ForeachMemberNames, EveryIteratedArrayLeavesTheMembersTheirNames) {
  EXPECT_EQ(
      CountHeld(Tally(kLikeNamedTypes,
                      std::string(kLikeNamedMembers) +
                          "  rand bit [3:0] m[2][2], a[int], dyn[], y, z;\n"
                          "  bit g[2][2];\n"
                          "  string t = \"ab\";\n"
                          "  constraint c {\n"
                          "    foreach (m[i, j]) m[i][j] == s.i + s.j;\n"
                          "    foreach (g[i, j]) y == s.j;\n"
                          "    foreach (a[k]) a[k] == d.k;\n"
                          "    foreach (t[i]) z == s.i;\n"
                          "    dyn.size() == 2;\n"
                          "    foreach (dyn[j]) dyn[j] == s.j; }\n"
                          "  function new(); a[5] = 0; a[9] = 0; endfunction\n",
                      "", "o.randomize()",
                      "o.m[0][0] == 11 && o.m[1][1] == 11 && o.y == 4 && "
                      "o.a[5] == 2 && o.a[9] == 2 && o.z == 7 && "
                      "o.dyn[0] == 4 && o.dyn[1] == 4")),
      kAll);
}

}  // namespace
