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

TEST(ArrayTypeKeySim, SetsAFixedSizeMemberOfItsType) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1, 2}, byte: 3};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "1 2 3\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { two_t c; int d [0:1]; byte n; } d_t;
  d_t m = '{two_t: '{1, 2}, byte: 3};
  initial $display("%0d %0d %0d %0d %0d", m.c[0], m.c[1], m.d[0], m.d[1], m.n);
endmodule
)",
               "1 2 1 2 3\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef two_t pair_t;
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{pair_t: '{1, 2}, byte: 3};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "1 2 3\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  two_t v = '{1, 2};
  d_t m;
  initial begin
    m = '{two_t: v, byte: 3};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "1 2 3\n");
  ExpectOutput(R"(module t;
  parameter N = 2;
  typedef int two_t [N];
  typedef struct { int c [N]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1, 2}, byte: 3};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "1 2 3\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1, 2}, byte: 5, two_t: '{3, 4}};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "3 4 5\n");
}

TEST(ArrayTypeKeySim, SetsAMemberOfSeveralDimensions) {
  ExpectOutput(R"(module t;
  typedef int m_t [2][3];
  typedef struct { int c [2][3]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{m_t: '{'{1, 2, 3}, '{4, 5, 6}}, byte: 7};
    $display("%0d %0d %0d %0d %0d", m.c[0][0], m.c[0][2], m.c[1][0], m.c[1][2],
        m.n);
  end
endmodule
)",
               "1 3 4 6 7\n");
  ExpectOutput(R"(module t;
  typedef int row_t [3];
  typedef row_t m_t [2];
  typedef struct { int c [2][3]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{m_t: '{'{1, 2, 3}, '{4, 5, 6}}, byte: 7};
    $display("%0d %0d %0d %0d %0d", m.c[0][0], m.c[0][2], m.c[1][0], m.c[1][2],
        m.n);
  end
endmodule
)",
               "1 3 4 6 7\n");
}

TEST(ArrayTypeKeySim, FindsTheTypeOfAPackage) {
  ExpectOutput(R"(package p;
  typedef int two_t [2];
endpackage
module t;
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{p::two_t: '{1, 2}, byte: 3};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "1 2 3\n");
}

TEST(ArrayTypeKeySim, SetsAMemberWhoseElementsHaveANamedType) {
  ExpectOutput(R"(module t;
  typedef struct { byte x; byte y; } e_t;
  typedef e_t two_t [2];
  typedef struct { e_t c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{'{1, 2}, '{3, 4}}, byte: 5};
    $display("%0d %0d %0d %0d %0d", m.c[0].x, m.c[0].y, m.c[1].x, m.c[1].y,
        m.n);
  end
endmodule
)",
               "1 2 3 4 5\n");
  ExpectOutput(R"(module t;
  typedef struct { byte x; byte y; } e_t;
  typedef e_t r_t;
  typedef r_t two_t [2];
  typedef struct { e_t c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{'{1, 2}, '{3, 4}}, byte: 5};
    $display("%0d %0d %0d %0d %0d", m.c[0].x, m.c[0].y, m.c[1].x, m.c[1].y,
        m.n);
  end
endmodule
)",
               "1 2 3 4 5\n");
  ExpectOutput(R"(package p;
  typedef int num_t;
endpackage
module t;
  typedef p::num_t two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1, 2}, byte: 3};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "1 2 3\n");
}

TEST(ArrayTypeKeySim, SetsAQueueAndADynamicArrayOfItsType) {
  ExpectOutput(R"(module t;
  typedef int q_t [$];
  typedef struct { q_t q; int n; } d_t;
  d_t m;
  initial begin
    m = '{q_t: '{1, 2}, int: 7};
    $display("%0d %0d %0d", m.q.size(), m.q[1], m.n);
  end
endmodule
)",
               "2 2 7\n");
  ExpectOutput(R"(module t;
  typedef int dyn_t [];
  typedef struct { int d []; int n; } d_t;
  d_t m;
  initial begin
    m = '{dyn_t: '{1, 2, 3}, int: 7};
    $display("%0d %0d %0d", m.d.size(), m.d[2], m.n);
  end
endmodule
)",
               "3 3 7\n");
  ExpectOutput(R"(module t;
  typedef int q_t [$:5];
  typedef struct { int q [$]; int n; } d_t;
  d_t m;
  initial begin
    m = '{q_t: '{1, 2, 3}, int: 7};
    $display("%0d %0d %0d", m.q.size(), m.q[2], m.n);
  end
endmodule
)",
               "3 3 7\n");
  ExpectOutput(R"(module t;
  typedef string sq_t [$];
  typedef real rq_t [$];
  typedef struct { string s [$]; real r [$]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{sq_t: '{"a", "b"}, rq_t: '{1.5}, byte: 3};
    $display("%0d %s %0.1f %0d", m.s.size(), m.s[1], m.r[0], m.n);
  end
endmodule
)",
               "2 b 1.5 3\n");
}

TEST(ArrayTypeKeySim, SetsAnAssociativeArrayOfItsType) {
  ExpectOutput(R"(module t;
  typedef int as_t [string];
  typedef struct { int a [string]; int n; } d_t;
  d_t m;
  initial begin
    m = '{as_t: '{"x": 1, "y": 2}, int: 5};
    $display("%0d %0d %0d", m.a.num(), m.a["x"], m.n);
  end
endmodule
)",
               "2 1 5\n");
  ExpectOutput(R"(module t;
  typedef string name_t;
  typedef int as_t [name_t];
  typedef struct { int a [string]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{as_t: '{"x": 1, "y": 2}, byte: 5};
    $display("%0d %0d %0d", m.a.num(), m.a["y"], m.n);
  end
endmodule
)",
               "2 2 5\n");
}

TEST(ArrayTypeKeySim, LeavesAnAssociativeArrayOfAnotherIndexType) {
  ExpectOutput(R"(module t;
  typedef int as_t [string];
  typedef struct { int a [int]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{default: 5, as_t: as_t'{"x": 1}};
    $display("%0d %0d %0d", m.a.num(), m.a[3], m.n);
  end
endmodule
)",
               "0 5 5\n");
  ExpectOutput(R"(module t;
  typedef int as_t [bit [7:0]];
  typedef struct { int a [bit [3:0]]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{default: 5, as_t: as_t'{1: 1}};
    $display("%0d %0d %0d", m.a.num(), m.a[3], m.n);
  end
endmodule
)",
               "0 5 5\n");
  ExpectOutput(R"(module t;
  typedef int as_t [int];
  typedef struct { int a [*]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{default: 5, as_t: as_t'{1: 1}};
    $display("%0d %0d %0d", m.a.num(), m.a[3], m.n);
  end
endmodule
)",
               "0 5 5\n");
}

TEST(ArrayTypeKeySim, ReachesAMemberInsideAnotherAndInAnArray) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  typedef struct { d_t in; byte k; } o_t;
  o_t m;
  d_t r [2];
  initial begin
    m = '{two_t: '{1, 2}, byte: 3};
    r = '{two_t: '{1, 2}, byte: 3};
    $display("%0d %0d %0d %0d, %0d %0d %0d", m.in.c[0], m.in.c[1], m.in.n, m.k,
        r[1].c[0], r[1].c[1], r[1].n);
  end
endmodule
)",
               "1 2 3 3, 1 2 3\n");
}

TEST(ArrayTypeKeySim, LeavesAnotherTypeToTheOtherKeys) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int n; int c [2]; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1, 2}, int: 7};
    $display("%0d %0d %0d", m.n, m.c[0], m.c[1]);
  end
endmodule
)",
               "7 1 2\n");
  ExpectOutput(R"(module t;
  typedef int down_t [1:0];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{int: 5, byte: 3, down_t: '{1, 2}};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "5 5 3\n");
  ExpectOutput(R"(module t;
  typedef int q_t [$];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{default: 6, q_t: '{1, 2}};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "6 6 6\n");
  ExpectOutput(R"(module t;
  typedef int unsigned two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{int: 8, byte: 3, two_t: '{1, 2}};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "8 8 3\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  int a [2];
  initial begin
    a = '{default: 3, two_t: '{1, 2}};
    $display("%0d %0d", a[0], a[1]);
  end
endmodule
)",
               "3 3\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; int k; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1, 2}, byte: 3, int: 9};
    $display("%0d %0d %0d %0d", m.c[0], m.c[1], m.k, m.n);
  end
endmodule
)",
               "1 2 9 3\n");
}

TEST(ArrayTypeKeySim, SetsAMemberOfAParameter) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  localparam d_t P = '{two_t: '{1, 2}, byte: 3};
  initial $display("%0d %0d %0d", P.c[0], P.c[1], P.n);
endmodule
)",
               "1 2 3\n");
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  localparam d_t P = '{two_t: '{1, 2}, byte: 3};
  logic [P.c[1]-1:0] v;
  logic [P.n-1:0] w;
  initial $display("%0d %0d", $bits(v), $bits(w));
endmodule
)",
               "2 3\n");
}

TEST(ArrayTypeKeySim, DISABLED_FindsTheTypeOfABlock) {
  ExpectOutput(R"(module t;
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    typedef int two_t [2];
    m = '{two_t: '{1, 2}, byte: 3};
    $display("%0d %0d %0d", m.c[0], m.c[1], m.n);
  end
endmodule
)",
               "1 2 3\n");
}

TEST(ArrayTypeKeySim, DISABLED_SetsAQueueOfHandles) {
  ExpectOutput(R"(module t;
  class C;
    int v = 4;
  endclass
  class D;
    int w = 5;
  endclass
  typedef C cq_t [$];
  typedef D dq_t [$];
  typedef struct { C q [$]; D r [$]; byte n; } d_t;
  d_t m;
  C c;
  D d;
  initial begin
    c = new;
    d = new;
    m = '{cq_t: '{c}, dq_t: '{d}, byte: 3};
    c = m.q[0];
    d = m.r[0];
    $display("%0d %0d %0d", c.v, d.w, m.n);
  end
endmodule
)",
               "4 5 3\n");
  ExpectOutput(R"(module t;
  class C;
    int v = 4;
  endclass
  typedef C c_t;
  typedef c_t cq_t [$];
  typedef struct { C q [$]; byte n; } d_t;
  d_t m;
  C c;
  initial begin
    c = new;
    m = '{cq_t: '{c}, byte: 3};
    c = m.q[0];
    $display("%0d %0d", c.v, m.n);
  end
endmodule
)",
               "4 3\n");
}

TEST(ArrayTypeKeySim, DISABLED_SetsADynamicArrayOfRows) {
  ExpectOutput(R"(module t;
  typedef int k_t [][2];
  typedef struct { int d [][2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{k_t: '{'{1, 2}, '{3, 4}}, byte: 7};
    $display("%0d %0d %0d %0d", m.d.size(), m.d[0][1], m.d[1][0], m.n);
  end
endmodule
)",
               "2 2 3 7\n");
}

TEST(ArrayTypeKeySim, DISABLED_MayNameAStructureByAnotherTypedef) {
  ExpectOutput(R"(module t;
  typedef struct { byte x; byte y; } e_t;
  typedef e_t r_t;
  typedef struct { e_t c; byte n; } d_t;
  d_t m;
  initial begin
    m = '{r_t: '{1, 2}, byte: 5};
    $display("%0d %0d %0d", m.c.x, m.c.y, m.n);
  end
endmodule
)",
               "1 2 5\n");
}

TEST(ArrayTypeKeySim, DISABLED_SetsTheRowsOfAMember) {
  ExpectOutput(R"(module t;
  typedef int two_t [2];
  typedef struct { int c [3][2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1, 2}, byte: 3};
    $display("%0d %0d, %0d %0d, %0d", m.c[0][0], m.c[0][1], m.c[2][0],
        m.c[2][1], m.n);
  end
endmodule
)",
               "1 2, 1 2, 3\n");
}

}  // namespace
