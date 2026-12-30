#include <gtest/gtest.h>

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

}  // namespace
