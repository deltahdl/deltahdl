#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(ValueOfAnArrayKeySim, SetsTheInnermostRows) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  int a [3][4][2];
  initial begin
    a = '{two_t: '{1, 2}};
    $display("%0d %0d, %0d %0d", a[0][0][0], a[0][0][1], a[2][3][0],
        a[2][3][1]);
  end
endmodule
)",
               "1 2, 1 2\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  int a [3][4][2] = '{two_t: '{1, 2}};
  initial
    $display("%0d %0d, %0d %0d", a[0][0][0], a[0][0][1], a[2][3][0],
        a[2][3][1]);
endmodule
)",
               "1 2, 1 2\n");
  ExpectOutput(R"(module t;
  typedef struct { byte x; byte y; } e_t;
  typedef e_t two_t [2];
  e_t a [3][4][2];
  initial begin
    a = '{two_t: '{'{1, 2}, '{1, 2}}};
    $display("%0d %0d %0d %0d", a[0][0][0].x, a[0][0][0].y, a[2][3][1].x,
        a[2][3][1].y);
  end
endmodule
)",
               "1 2 1 2\n");
}

TEST(ValueOfAnArrayKeySim, SetsTheInnermostRowsOfAParameter) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  localparam int P [3][4][2] = '{two_t: '{1, 2}};
  logic [P[2][3][1]-1:0] v;
  initial $display("%0d %0d %0d", P[0][0][0], P[2][3][1], $bits(v));
endmodule
)",
               "1 2 2\n");
}

TEST(ValueOfAnArrayKeySim, StandsBesideADefaultAndAnIndex) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  int a [3][4][2];
  int b [4][2];
  initial begin
    b = '{default: 7};
    a = '{two_t: '{1, 2}, default: b};
    $display("%0d %0d, %0d %0d", a[0][0][0], a[0][0][1], a[2][3][0],
        a[2][3][1]);
  end
endmodule
)",
               "1 2, 1 2\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  int a [3][4][2];
  initial begin
    a = '{default: 7, two_t: '{1, 2}};
    $display("%0d %0d, %0d %0d", a[0][0][0], a[0][0][1], a[2][3][0],
        a[2][3][1]);
  end
endmodule
)",
               "1 2, 1 2\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  int a [3][4][2];
  initial begin
    a = '{0: '{default: 9}, two_t: '{1, 2}};
    $display("%0d %0d, %0d %0d", a[0][0][0], a[0][0][1], a[2][3][0],
        a[2][3][1]);
  end
endmodule
)",
               "9 9, 1 2\n");
}

TEST(ValueOfAnArrayKeySim, SetsTheRowsRightBelow) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  int a [3][2];
  initial begin
    a = '{two_t: '{1, 2}};
    $display("%0d %0d, %0d %0d", a[0][0], a[0][1], a[2][0], a[2][1]);
  end
endmodule
)",
               "1 2, 1 2\n");
}

TEST(ValueOfAnArrayKeySim, SetsTheMembersOfStructuresInAnArray) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef byte pair_t [2];
  typedef struct { int c [2]; byte d [2]; int n; } d_t;
  d_t r [2];
  initial begin
    r = '{two_t: '{1, 2}, pair_t: '{5, 6}, int: 7};
    $display("%0d %0d, %0d %0d, %0d", r[1].c[0], r[1].c[1], r[1].d[0],
        r[1].d[1], r[1].n);
  end
endmodule
)",
               "1 2, 5 6, 7\n");
}

TEST(ValueOfAnArrayKeySim, SetsNothingOfAnotherArrayType) {
  ExpectOutput(R"(module t;
  typedef int three_t [3];
  int a [3][4][2];
  initial begin
    a = '{three_t: three_t'{1, 2, 3}, default: 0};
    $display("%0d %0d", a[0][0][0], a[2][3][1]);
  end
endmodule
)",
               "0 0\n");
}

TEST(ValueOfAnArrayKeySim, YieldsToTheMembersName) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  int v [2];
  initial begin
    v = '{3, 4};
    m = '{two_t: v, c: '{1, 2}, byte: 5};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "1 2 5\n");
}

TEST(EnumerationArrayPatternRun,
     EachItemSetsAnElementOfTheEnumerationsDimension) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          R"(typedef enum logic signed [7:0] {none = 0, one = 1, most = 127, all = -1} [1:0] marks;
module c(input var marks n);
  initial #2 $display("%h", n);
endmodule
module t;
  marks m = '{all, none};
  enum logic signed [7:0] {zip = 0, top = 127, full = -1} [1:0] k = '{top, full};
  marks p;
  c u('{one, all});
  initial begin
    p = '{none, all};
    #1 $display("%h %h %h %h %h", m, k, p, m[1], m[0]);
  end
endmodule
)",
          f),
      "ff00 7fff 00ff ff 00\n01ff\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EnumerationArrayPatternRun, TwoDimensionsTakeNestedPatterns) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef enum logic [7:0] {none, one, two, three} [1:0][2:0] marks;
  marks m = '{'{one, two, three}, '{three, two, one}};
  initial #1 $display("%h %h %h", m, m[1], m[0][1]);
endmodule
)",
                       f),
            "010203030201 010203 02\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
