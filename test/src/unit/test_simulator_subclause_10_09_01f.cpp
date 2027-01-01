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

TEST(WholeStructureDefaultSim, AnElementOrAMemberTakesItWhole) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  function automatic s_t f(); return '{3, 6}; endfunction
  s_t src [2] = '{'{5, 8}, '{7, 9}};
  o_t o = '{'{2, 4}, 1};
  s_t w [2]; s_t x [2]; s_t y [2]; s_t z [2];
  initial begin
    w = '{default: s_t'{1, 4}};
    x = '{default: f()};
    y = '{default: src[1]};
    z = '{default: o.in};
    $display("%0d %0d, %0d %0d", w[1].a, w[1].b, x[1].a, x[1].b);
    $display("%0d %0d, %0d %0d", y[1].a, y[1].b, z[1].a, z[1].b);
  end
endmodule
)",
               "1 4, 3 6\n7 9, 2 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  function automatic s_t f(); return '{3, 6}; endfunction
  s_t src [2] = '{'{5, 8}, '{7, 9}};
  o_t o = '{'{2, 4}, 1};
  s_t w [2][2]; s_t x [2][2]; s_t y [2][2]; s_t z [2][2];
  initial begin
    w = '{default: s_t'{1, 4}};
    x = '{default: f()};
    y = '{default: src[1]};
    z = '{default: o.in};
    $display("%0d %0d, %0d %0d", w[1][0].a, w[1][0].b, x[1][0].a, x[1][0].b);
    $display("%0d %0d, %0d %0d", y[1][0].a, y[1][0].b, z[1][0].a, z[1][0].b);
  end
endmodule
)",
               "1 4, 3 6\n7 9, 2 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  function automatic s_t f(); return '{3, 6}; endfunction
  localparam s_t P = '{8, 1};
  s_t src [2] = '{'{5, 8}, '{7, 9}};
  o_t o = '{'{2, 4}, 1};
  o_t w, x, y, z, p;
  initial begin
    w = '{n: 0, default: s_t'{1, 4}};
    x = '{n: 0, default: f()};
    y = '{n: 0, default: src[1]};
    z = '{n: 0, default: o.in};
    p = '{n: 0, default: P};
    $display("%0d %0d, %0d %0d", w.in.a, w.in.b, x.in.a, x.in.b);
    $display("%0d %0d, %0d %0d", y.in.a, y.in.b, z.in.a, z.in.b);
    $display("%0d %0d", p.in.a, p.in.b);
  end
endmodule
)",
               "1 4, 3 6\n7 9, 2 4\n8 1\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  localparam s_t P = '{8, 1};
  s_t m [2];
  s_t n [2][2];
  initial begin
    m = '{default: P};
    n = '{default: P};
    $display("%0d %0d, %0d %0d", m[1].a, m[1].b, n[1][0].a, n[1][0].b);
  end
endmodule
)",
               "8 1, 8 1\n");
}

TEST(WholeStructureDefaultSim, AConditionalAndAQueuesElementAreTakenWhole) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  s_t x = '{1, 4};
  s_t y = '{3, 6};
  s_t q [$];
  bit c;
  s_t m [2];
  s_t k [2];
  s_t w [2][2];
  o_t o;
  initial begin
    q.push_back(x);
    q.push_back(y);
    c = 1;
    m = '{default: c ? y : x};
    w = '{default: c ? x : y};
    o = '{n: 0, default: c ? y : x};
    k = '{default: q[1]};
    $display("%0d %0d, %0d %0d", m[1].a, m[1].b, w[1][0].a, w[1][0].b);
    $display("%0d %0d, %0d %0d", o.in.a, o.in.b, k[1].a, k[1].b);
  end
endmodule
)",
               "3 6, 1 4\n3 6, 3 6\n");
}

TEST(WholeStructureDefaultSim, AnotherTypeGoesOnToTheMembers) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct packed { logic [3:0] h; logic [3:0] l; } p_t;
  function automatic p_t g(); return 8'h25; endfunction
  p_t q [2] = '{8'h11, 8'h12};
  s_t m [2];
  s_t n [2][2];
  s_t o [2];
  initial begin
    m = '{default: g()};
    n = '{default: g()};
    o = '{default: q[1]};
    $display("%0h %0h, %0h %0h", m[1].a, m[1].b, n[1][0].a, n[1][0].b);
    $display("%0h %0h", o[1].a, o[1].b);
  end
endmodule
)",
               "25 25, 25 25\n12 12\n");
}

TEST(RenamedStructureSim, ADefaultOfItsTypeIsTakenWhole) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef s_t r_t;
  function automatic r_t f(); return '{3, 6}; endfunction
  r_t one = '{1, 4};
  s_t m [2];
  s_t n [2];
  initial begin
    m = '{default: one};
    n = '{default: f()};
    $display("%0d %0d, %0d %0d", m[1].a, m[1].b, n[1].a, n[1].b);
  end
endmodule
)",
               "1 4, 3 6\n");
}

TEST(RenamedStructureSim, ABlocksVariableAFormalAndAResultHaveItsMembers) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef s_t r_t;
  function automatic r_t f(); f = '{b: 6, a: 3}; endfunction
  function automatic int g(r_t x); return x.a * 10 + x.b; endfunction
  s_t v;
  s_t m [2];
  initial begin : blk
    r_t w;
    v = r_t'{b: 4, a: 1};
    $display("%0d %0d", v.a, v.b);
    v = f();
    $display("%0d %0d", v.a, v.b);
    w = '{b: 8, a: 7};
    $display("%0d %0d %0d", w.a, w.b, g('{b: 2, a: 5}));
    m = '{default: r_t'{b: 4, a: 1}};
    $display("%0d %0d", m[1].a, m[1].b);
  end
endmodule
)",
               "1 4\n3 6\n7 8 52\n1 4\n");
}

TEST(RenamedStructureSim, ARenamingOfAPackageOrTheUnitHasItsMembers) {
  ExpectOutput(R"(typedef struct { logic [7:0] a; int b; } s_t;
typedef s_t r_t;
package pk;
  typedef struct { int n; byte m; } q_t;
  typedef q_t k_t;
  typedef k_t j_t;
  function automatic j_t h(); h = '{m: 9, n: 4}; endfunction
endpackage
module t;
  typedef r_t u_t;
  typedef pk::j_t w_t;
  initial begin : blk
    u_t x;
    w_t y;
    pk::k_t z;
    x = '{b: 6, a: 3};
    y = pk::h();
    z = '{m: 2, n: 1};
    x.b = x.b + 1;
    $display("%0d %0d, %0d %0d, %0d %0d", x.a, x.b, y.n, y.m, z.n, z.m);
  end
endmodule
)",
               "3 7, 4 9, 1 2\n");
}

TEST(RenamedStructureSim, AUnionAndAPackedStructureHaveTheirMembers) {
  ExpectOutput(R"(module t;
  typedef union { int i; byte c; } u_t;
  typedef u_t v_t;
  typedef struct packed { logic [3:0] h; logic [3:0] l; } k_t;
  typedef k_t n_t;
  typedef k_t [1:0] p_t;
  function automatic n_t f(); f = '{l: 4'h5, h: 4'h2}; endfunction
  initial begin : blk
    v_t v;
    n_t n;
    p_t p;
    v.i = 7;
    n = '{l: 4'h1, h: 4'ha};
    p = '{f(), n};
    $display("%0d %h %h %h", v.i, n.h, n.l, f());
    $display("%h %0d", p, $bits(p));
  end
endmodule
)",
               "7 a 1 25\n25a1 16\n");
}

TEST(KeysIntoStructuresSim, ATypeKeyAndADefaultReachEachMember) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][3];
  initial begin
    m = '{int: 7, default: 2};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][2].a, m[0][2].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][2].a, m[1][2].b);
  end
endmodule
)",
               "2 7, 2 7\n2 7, 2 7\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][3];
  initial begin
    m = '{default: 5};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][2].a, m[0][2].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][2].a, m[1][2].b);
  end
endmodule
)",
               "5 5, 5 5\n5 5, 5 5\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][2] = '{int: 7, default: 2};
  s_t n [2][2] = '{default: 5};
  initial begin
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[1][1].a, m[1][1].b);
    $display("%0d %0d, %0d %0d", n[0][0].a, n[0][0].b, n[1][1].a, n[1][1].b);
  end
endmodule
)",
               "2 7, 2 7\n5 5, 5 5\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][2][2];
  initial begin
    m = '{int: 7, default: 2};
    $display("%0d %0d, %0d %0d", m[0][0][0].a, m[0][0][0].b, m[0][1][1].a,
        m[0][1][1].b);
    $display("%0d %0d, %0d %0d", m[1][0][1].a, m[1][0][1].b, m[1][1][1].a,
        m[1][1][1].b);
  end
endmodule
)",
               "2 7, 2 7\n2 7, 2 7\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  initial begin : blk
    s_t m [2][2];
    m = '{int: 7, default: 2};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[1][1].a, m[1][1].b);
    m = '{default: 5};
    $display("%0d %0d, %0d %0d", m[0][1].a, m[0][1].b, m[1][0].a, m[1][0].b);
  end
endmodule
)",
               "2 7, 2 7\n5 5, 5 5\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { int n; s_t in; } o_t;
  o_t m [2][2];
  initial begin
    m = '{int: 7, default: 2};
    $display("%0d %0d %0d", m[0][0].n, m[0][0].in.a, m[0][0].in.b);
    $display("%0d %0d %0d", m[1][1].n, m[1][1].in.a, m[1][1].in.b);
  end
endmodule
)",
               "7 2 7\n7 2 7\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t two [2][2]; s_t one [2];
  initial begin
    two = '{int: 7, default: 2}; one = '{int: 7, default: 2};
    $display("%0d %0d, %0d %0d", two[1][1].a, two[1][1].b, one[1].a, one[1].b);
  end
endmodule
)",
               "2 7, 2 7\n");
}

TEST(KeysIntoStructuresSim, ARowsKeysReachItsStructures) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][2];
  initial begin
    m = '{0: '{default: 3}, int: 7, default: 2};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
               "3 3, 3 3\n2 7, 2 7\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef s_t row_t [2];
  s_t m [2][2];
  initial begin
    m = '{row_t: '{default: 4}};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
               "4 4, 4 4\n4 4, 4 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][2];
  initial begin
    m = '{'{int: 7, default: 2}, '{default: 1}};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
               "2 7, 2 7\n1 1, 1 1\n");
}

TEST(KeysIntoStructuresSim, EachKeyAloneReachesEveryMember) {
  ExpectOutput(R"(module t;
  typedef struct { int a; int b; } u_t;
  u_t m [2][2];
  u_t n [2][2] = '{int: 7};
  initial begin
    m = '{int: 7};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[1][1].a, m[1][1].b);
    $display("%0d %0d, %0d %0d", n[0][0].a, n[0][0].b, n[1][1].a, n[1][1].b);
  end
endmodule
)",
               "7 7, 7 7\n7 7, 7 7\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { int a; int b; } i_t;
  s_t m [2][2][2];
  i_t k [2][2][2];
  initial begin
    m = '{default: 5};
    k = '{int: 7};
    $display("%0d %0d, %0d %0d", m[0][0][0].a, m[0][0][0].b, m[1][0][1].a,
        m[1][0][1].b);
    $display("%0d %0d, %0d %0d", k[0][0][0].a, k[0][0][0].b, k[1][0][1].a,
        k[1][0][1].b);
  end
endmodule
)",
               "5 5, 5 5\n7 7, 7 7\n");
}

TEST(KeysIntoStructuresSim, StringsRealsAndConstantsTakeTheirKeys) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef string str_t;
  typedef struct { string s; real r; int n; } e_t;
  e_t m [2][2];
  e_t d [2][2] = '{str_t: "yo", real: 1.5, default: 4};
  initial begin
    m = '{int: 3, str_t: "hi", default: 2.5};
    $display("%s %0.2f %0d", m[0][0].s, m[0][0].r, m[0][0].n);
    $display("%s %0.2f %0d", m[1][1].s, m[1][1].r, m[1][1].n);
    $display("%s %0.2f %0d", d[1][0].s, d[1][0].r, d[1][0].n);
  end
endmodule
)",
               "hi 2.50 3\nhi 2.50 3\nyo 1.50 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  localparam s_t P [2][2] = '{int: 7, default: 2};
  parameter s_t Q [2][2] = '{default: 5};
  initial begin
    $display("%0d %0d, %0d %0d", P[0][0].a, P[0][0].b, P[1][1].a, P[1][1].b);
    $display("%0d %0d, %0d %0d", Q[0][1].a, Q[0][1].b, Q[1][0].a, Q[1][0].b);
  end
endmodule
)",
               "2 7, 2 7\n5 5, 5 5\n");
}

TEST(KeysIntoStructuresSim, ADefaultOfTheElementsOrARowsTypeIsTakenWhole) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t one = '{1, 4};
  s_t m [2][2];
  initial begin
    m = '{default: one};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
               "1 4, 1 4\n1 4, 1 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t row [2] = '{'{1, 4}, '{3, 6}};
  s_t m [2][2];
  initial begin
    m = '{default: row};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
               "1 4, 3 6\n1 4, 3 6\n");
}

TEST(KeysIntoStructuresSim, DISABLED_ARowOfAQueueTakesItsKeys) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t q [$][2];
  initial begin
    q = '{'{int: 7, default: 2}, '{default: 5}};
    $display("%0d %0d, %0d %0d", q[0][0].a, q[0][0].b, q[0][1].a, q[0][1].b);
    $display("%0d %0d, %0d %0d", q[1][0].a, q[1][0].b, q[1][1].a, q[1][1].b);
  end
endmodule
)",
               "2 7, 2 7\n5 5, 5 5\n");
}

TEST(KeysOfAllMembersSim, CoverTheStructuresOfAnArrayTogether) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef logic [7:0] f_t;
  s_t m [2][2];
  initial begin
    m = '{int: 7, f_t: 2};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
               "2 7, 2 7\n2 7, 2 7\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef logic [7:0] f_t;
  s_t m [2];
  s_t n [2] = '{int: 7, f_t: 2};
  initial begin
    m = '{int: 7, f_t: 2};
    $display("%0d %0d, %0d %0d", m[0].a, m[0].b, m[1].a, m[1].b);
    $display("%0d %0d, %0d %0d", n[0].a, n[0].b, n[1].a, n[1].b);
  end
endmodule
)",
               "2 7, 2 7\n2 7, 2 7\n");
}

TEST(KeysOfAllMembersSim, CoverTheMembersInsideAMember) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef logic [7:0] f_t;
  typedef struct { int n; s_t in; } o_t;
  o_t m [2];
  initial begin
    m = '{int: 7, f_t: 2};
    $display("%0d %0d %0d", m[0].n, m[0].in.a, m[0].in.b);
    $display("%0d %0d %0d", m[1].n, m[1].in.a, m[1].in.b);
  end
endmodule
)",
               "7 2 7\n7 2 7\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef logic [7:0] f_t;
  typedef struct { int n; s_t in; } o_t;
  o_t o;
  initial begin
    o = '{int: 7, f_t: 2};
    $display("%0d %0d %0d", o.n, o.in.a, o.in.b);
  end
endmodule
)",
               "7 2 7\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef logic [7:0] f_t;
  typedef struct { logic [7:0] a; int v [2]; } e_t;
  e_t m [2];
  e_t o;
  initial begin
    m = '{int: 7, f_t: 2};
    o = '{int: 7, f_t: 2};
    $display("%0d %0d %0d", m[1].a, m[1].v[0], m[1].v[1]);
    $display("%0d %0d %0d", o.a, o.v[0], o.v[1]);
  end
endmodule
)",
               "2 7 7\n2 7 7\n");
}

TEST(KeyOfAStructureSim, GivesEachElementItsValue) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][2];
  initial begin
    m = '{s_t: '{1, 4}};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
               "1 4, 1 4\n1 4, 1 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][2];
  initial begin
    m = '{s_t: '{b: 4, a: 1}};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
               "1 4, 1 4\n1 4, 1 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][3] = '{s_t: '{1, 4}};
  initial begin
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][2].a, m[0][2].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][2].a, m[1][2].b);
  end
endmodule
)",
               "1 4, 1 4\n1 4, 1 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][2][2];
  initial begin
    m = '{s_t: '{1, 4}};
    $display("%0d %0d, %0d %0d", m[0][0][0].a, m[0][0][0].b, m[0][1][1].a,
        m[0][1][1].b);
    $display("%0d %0d, %0d %0d", m[1][0][1].a, m[1][0][1].b, m[1][1][1].a,
        m[1][1][1].b);
  end
endmodule
)",
               "1 4, 1 4\n1 4, 1 4\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2][2];
  initial begin
    m = '{0: '{'{5, 6}, '{7, 8}}, s_t: '{1, 4}};
    $display("%0d %0d, %0d %0d", m[0][0].a, m[0][0].b, m[0][1].a, m[0][1].b);
    $display("%0d %0d, %0d %0d", m[1][0].a, m[1][0].b, m[1][1].a, m[1][1].b);
  end
endmodule
)",
               "5 6, 7 8\n1 4, 1 4\n");
}

TEST(KeyOfAStructureSim, GivesEachMemberItsValue) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  o_t m [2];
  o_t k [2][2];
  initial begin
    m = '{s_t: '{2, 5}, int: 8};
    k = '{s_t: '{3, 6}, int: 9};
    $display("%0d %0d %0d", m[1].in.a, m[1].in.b, m[1].n);
    $display("%0d %0d %0d", k[1][0].in.a, k[1][0].in.b, k[1][0].n);
  end
endmodule
)",
               "2 5 8\n3 6 9\n");
}

TEST(PatternUnderAKeySim, AnElementTakesItByMemberName) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  s_t m [2];
  s_t n [2] = '{1: '{b: 6, a: 5}, default: 3};
  s_t k [2];
  initial begin
    m = '{0: '{b: 6, a: 5}, default: 3};
    k = '{s_t: '{b: 4, a: 1}};
    $display("%0d %0d, %0d %0d", m[0].a, m[0].b, m[1].a, m[1].b);
    $display("%0d %0d, %0d %0d", n[0].a, n[0].b, n[1].a, n[1].b);
    $display("%0d %0d, %0d %0d", k[0].a, k[0].b, k[1].a, k[1].b);
  end
endmodule
)",
               "5 6, 3 3\n3 3, 5 6\n1 4, 1 4\n");
}

TEST(PatternUnderAKeySim, AMemberTakesItByMemberName) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  typedef struct { o_t o; int k; } q_t;
  o_t o;
  o_t m [2];
  q_t q;
  initial begin
    o = '{s_t: '{b: 4, a: 1}, int: 7};
    m = '{s_t: '{b: 5, a: 2}, int: 8};
    q = '{s_t: '{b: 6, a: 3}, int: 9};
    $display("%0d %0d %0d", o.in.a, o.in.b, o.n);
    $display("%0d %0d %0d", m[1].in.a, m[1].in.b, m[1].n);
    $display("%0d %0d %0d %0d", q.o.in.a, q.o.in.b, q.o.n, q.k);
  end
endmodule
)",
               "1 4 7\n2 5 8\n3 6 9 9\n");
}

TEST(RowTypeKeySim, LeavesRowsOfAnotherSignOrWidthToTheDefault) {
  ExpectOutput(R"(module t;
  typedef int unsigned two_t [2];
  int a [3][2];
  int b [3][2] = '{two_t: two_t'{1, 2}, default: 8};
  initial begin
    a = '{two_t: two_t'{1, 2}, default: 8};
    $display("%0d %0d, %0d %0d", a[0][0], a[2][1], b[0][0], b[2][1]);
  end
endmodule
)",
               "8 8, 8 8\n");
  ExpectOutput(R"(module t;
  typedef logic [7:0] two_t [2];
  logic [15:0] a [3][2];
  initial begin
    a = '{two_t: two_t'{1, 2}, default: 16'h1234};
    $display("%0d %0d", a[0][0], a[2][1]);
  end
endmodule
)",
               "4660 4660\n");
}

TEST(RowTypeKeySim, SetsRowsOfTheSameElements) {
  ExpectOutput(R"(module t;
  typedef int unsigned two_t [2];
  typedef logic [7:0] byte_t [2];
  int unsigned a [3][2];
  logic [7:0] b [3][2];
  initial begin
    a = '{two_t: '{1, 2}, default: 8};
    b = '{byte_t: '{1, 2}, default: 8};
    $display("%0d %0d, %0d %0d", a[0][0], a[2][1], b[0][0], b[2][1]);
  end
endmodule
)",
               "1 2, 1 2\n");
}

TEST(DefaultThatIsNoStructureSim, SpreadsAConditionalAndASelectOverTheMembers) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  bit c;
  s_t m [2];
  s_t n [2][2];
  initial begin
    c = 1;
    m = '{default: c ? 5 : 6};
    n = '{default: c ? 5 : 6};
    $display("%0d %0d, %0d %0d", m[1].a, m[1].b, n[1][0].a, n[1][0].b);
  end
endmodule
)",
               "5 5, 5 5\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  logic [7:0] w;
  s_t m [2];
  s_t n [2][2];
  initial begin
    w = 8'h34;
    m = '{default: w[2]};
    n = '{default: w[2]};
    $display("%0d %0d, %0d %0d", m[1].a, m[1].b, n[1][0].a, n[1][0].b);
  end
endmodule
)",
               "1 1, 1 1\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  logic [7:0] w;
  s_t m [2];
  s_t n [2][2];
  initial begin
    w = 8'h34;
    m = '{default: w[7:4]};
    n = '{default: w[7:4]};
    $display("%0d %0d, %0d %0d", m[1].a, m[1].b, n[1][0].a, n[1][0].b);
  end
endmodule
)",
               "3 3, 3 3\n");
}

TEST(DefaultThatIsNoStructureSim, SpreadsAConditionalOfPackedStructures) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct packed { logic [3:0] h; logic [3:0] l; } p_t;
  typedef struct packed { logic [1:0] t; logic [5:0] u; } r_t;
  bit c;
  p_t p;
  s_t m [2];
  initial begin
    c = 1;
    p = 8'h25;
    m = '{default: c ? p : 8'h12};
    $display("%0h %0h", m[1].a, m[1].b);
  end
endmodule
)",
               "25 25\n");
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct packed { logic [3:0] h; logic [3:0] l; } p_t;
  typedef struct packed { logic [1:0] t; logic [5:0] u; } r_t;
  bit c;
  p_t p;
  r_t r;
  s_t m [2];
  s_t k [2];
  initial begin
    c = 1;
    p = 8'h25;
    r = 8'h47;
    m = '{default: c ? p : r};
    k = '{default: c ? r : p};
    $display("%0h %0h, %0h %0h", m[1].a, m[1].b, k[1].a, k[1].b);
  end
endmodule
)",
               "25 25, 47 47\n");
}

TEST(DefaultThatIsNoStructureSim, SpreadsThemOverAMembersStructure) {
  ExpectOutput(R"(module t;
  typedef struct { logic [7:0] a; int b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  bit c;
  logic [7:0] w;
  o_t x, y, z;
  initial begin
    c = 1;
    w = 8'h34;
    x = '{n: 0, default: c ? 5 : 6};
    y = '{n: 0, default: w[2]};
    z = '{n: 0, default: w[7:4]};
    $display("%0d %0d, %0d %0d, %0d %0d", x.in.a, x.in.b, y.in.a, y.in.b,
        z.in.a, z.in.b);
  end
endmodule
)",
               "5 5, 1 1, 3 3\n");
}

TEST(DefaultOfTheSameDeclarationSim, AnotherSpecializationsIsNoWholeElement) {
  ExpectOutput(R"(class c_t #(int W = 8);
  typedef struct packed { logic [W-1:0] a; logic [W-1:0] b; } p_t;
endclass
module t;
  c_t#(4)::p_t v, j [2];
  c_t#(8)::p_t k [2];
  initial begin
    v = 8'h25;
    k = '{default: v};
    j = '{default: v};
    $display("%0h %0h, %0h %0h", k[1].a, k[1].b, j[1].a, j[1].b);
  end
endmodule
)",
               "25 25, 2 5\n");
}

TEST(DefaultOfTheSameDeclarationSim,
     AConditionalOfTwoSpecializationsIsNoStructure) {
  ExpectOutput(R"(class c_t #(int W = 8);
  typedef struct packed { logic [W-1:0] a; logic [W-1:0] b; } p_t;
endclass
module t;
  c_t#(4)::p_t v, j [2], k [2];
  c_t#(8)::p_t w;
  bit c;
  initial begin
    v = 8'h25;
    w = 16'h1234;
    c = 1;
    j = '{default: c ? v : w};
    c = 0;
    k = '{default: c ? v : w};
    $display("%0h %0h, %0h %0h", j[1].a, j[1].b, k[1].a, k[1].b);
  end
endmodule
)",
               "5 5, 4 4\n");
}

TEST(DefaultOfTheSameDeclarationSim,
     DISABLED_ATypeTakenThroughAPortIsTheConnectedInterfaces) {
  ExpectOutput(R"(interface ifc;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
  p_t v;
endinterface
module sub (ifc i);
  typedef i.p_t q_t;
  q_t k [2];
endmodule
module t;
  ifc x ();
  ifc y ();
  sub u (x);
  sub w (y);
  initial begin
    x.v = 8'h25;
    u.k = '{default: x.v};
    w.k = '{default: x.v};
    $display("%0h %0h, %0h %0h", u.k[1].a, u.k[1].b, w.k[1].a, w.k[1].b);
  end
endmodule
)",
               "2 5, 5 5\n");
}

}  // namespace
