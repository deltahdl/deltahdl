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

TEST(TypeKeyOfArrayMemberSim, CoversAQueueAndADynamicArray) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7};
    $display("%0d", m.n);
  end
endmodule
)",
               "7\n");
  ExpectOutput(R"(module t;
  typedef struct { int d []; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7};
    $display("%0d", m.n);
  end
endmodule
)",
               "7\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m = '{int: 7};
  initial $display("%0d", m.n);
endmodule
)",
               "7\n");
  ExpectOutput(R"(module t;
  int q [$];
  initial q = '{int: 7};
endmodule
)",
               "");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7, default: 0};
    $display("%0d", m.n);
  end
endmodule
)",
               "7\n");
}

TEST(TypeKeyOfArrayMemberSim, CoversThemInTheStructuresOfAnArray) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int n; } d_t;
  d_t m [2];
  initial begin
    m = '{int: 7};
    $display("%0d", m[1].n);
  end
endmodule
)",
               "7\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m [2] = '{int: 7};
  initial $display("%0d %0d", m[0].n, m[1].n);
endmodule
)",
               "7 7\n");
}

TEST(TypeKeyOfArrayMemberSim, CoversThemInsideAMember) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  typedef struct { d_t in; int k; } o_t;
  o_t m;
  initial begin
    m = '{int: 7};
    $display("%0d %0d", m.in.n, m.k);
  end
endmodule
)",
               "7 7\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  typedef struct { d_t in; int k; } o_t;
  o_t m [2] = '{int: 7};
  initial $display("%0d %0d", m[1].in.n, m[1].k);
endmodule
)",
               "7 7\n");
}

TEST(TypeKeyOfArrayMemberSim, LeavesThemToBeUsedLikeAnyOther) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7};
    m.q.delete();
    m.q.push_back(3);
    m.d = new[2];
    m.d[1] = 5;
    $display("%0d %0d, %0d %0d, %0d", m.q.size(), m.q[0], m.d.size(), m.d[1],
        m.n);
  end
endmodule
)",
               "1 3, 2 5, 7\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7, default: 0};
    m.q.delete();
    m.q.push_back(3);
    m.d = new[2];
    m.d[1] = 5;
    $display("%0d %0d, %0d %0d", m.q.size(), m.q[0], m.d.size(), m.d[1]);
  end
endmodule
)",
               "1 3, 2 5\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int d []; int n; } d_t;
  d_t m;
  initial begin
    m = '{default: 7};
    m.q.delete();
    m.q.push_back(3);
    m.d = new[2];
    m.d[1] = 5;
    $display("%0d %0d, %0d %0d", m.q.size(), m.q[0], m.d.size(), m.d[1]);
  end
endmodule
)",
               "1 3, 2 5\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int n; } d_t;
  d_t m;
  int wrong;
  initial begin
    m = '{int: 7, default: 0};
    foreach (m.q[i]) if (m.q[i] != 7) wrong++;
    $display("%0d %0d", wrong, m.n == 7);
  end
endmodule
)",
               "0 1\n");
}

TEST(TypeKeyOfArrayMemberSim, CoversAnAssociativeArray) {
  ExpectOutput(R"(module t;
  typedef struct { int a [string]; int n; } d_t;
  d_t m;
  initial begin
    m = '{int: 7};
    $display("%0d", m.n);
  end
endmodule
)",
               "7\n");
}

TEST(DefaultOfArrayMemberSim,
     TakesNoElementOfAnotherStructuresQueueOrDynamicArray) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int n; } d_t;
  d_t a, m;
  int wrong [3];
  initial begin
    a.q.push_back(4);
    a.q.push_back(4);
    m = '{default: 1};
    foreach (m.q[i]) if (m.q[i] != 1) wrong[0]++;
    m = '{default: 2};
    foreach (m.q[i]) if (m.q[i] != 2) wrong[1]++;
    m = '{default: 3};
    foreach (m.q[i]) if (m.q[i] != 3) wrong[2]++;
    $display("%0d %0d %0d, %0d %0d", wrong[0], wrong[1], wrong[2], a.q.size(),
        a.q[1]);
  end
endmodule
)",
               "0 0 0, 2 4\n");
  ExpectOutput(R"(module t;
  typedef struct { int d []; int n; } d_t;
  d_t a, m;
  int wrong [2];
  initial begin
    a.d = new[3];
    a.d[2] = 4;
    m = '{default: 1};
    foreach (m.d[i]) if (m.d[i] != 1) wrong[0]++;
    m = '{default: 2};
    foreach (m.d[i]) if (m.d[i] != 2) wrong[1]++;
    $display("%0d %0d, %0d %0d", wrong[0], wrong[1], a.d.size(), a.d[2]);
  end
endmodule
)",
               "0 0, 3 4\n");
  ExpectOutput(R"(module t;
  typedef struct { int p; int q; } e_t;
  typedef struct { e_t q [$]; int n; } d_t;
  d_t x, m;
  e_t e;
  int wrong;
  initial begin
    x.q.push_back('{4, 4});
    x.q.push_back('{4, 4});
    m = '{default: 1};
    foreach (m.q[i]) begin
      e = m.q[i];
      if (e.p != 1 || e.q != 1) wrong++;
    end
    e = x.q[1];
    $display("%0d %0d, %0d %0d", wrong, m.n, x.q.size(), e.q);
  end
endmodule
)",
               "0 1, 2 4\n");
}

TEST(DefaultOfArrayMemberSim, DoesSoBesideATypeKey) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int a [int]; byte b; } d_t;
  d_t x, m;
  int wrong [2];
  int held [2];
  byte b;
  initial begin
    x.q.push_back(4);
    x.q.push_back(4);
    x.a[1] = 4;
    x.a[2] = 4;
    m = '{byte: 3, default: 1};
    foreach (m.q[i]) if (m.q[i] != 1) wrong[0]++;
    held[0] = m.a.num();
    b = m.b;
    m = '{int: 2, default: 1};
    foreach (m.q[i]) if (m.q[i] != 2) wrong[1]++;
    held[1] = m.a.num();
    $display("%0d %0d %0d, %0d %0d %0d", wrong[0], held[0], b, wrong[1],
        held[1], m.b);
  end
endmodule
)",
               "0 0 3, 0 0 1\n");
}

TEST(DefaultOfArrayMemberSim, IsWhatAnAssociativeArrayGivesForAMissingEntry) {
  ExpectOutput(R"(module t;
  typedef struct { int a [string]; int n; } d_t;
  d_t m;
  initial begin
    m = '{default: 7};
    $display("%0d %0d %0d", m.a["x"], m.a.num(), m.n);
  end
endmodule
)",
               "7 0 7\n");
  ExpectOutput(R"(module t;
  typedef struct { int a [int]; int n; } d_t;
  d_t b, m;
  int seen [3];
  initial begin
    b.a[1] = 4;
    b.a[2] = 4;
    m = '{default: 1};
    seen[0] = m.a.num();
    m = '{default: 2};
    seen[1] = m.a.num();
    m = '{default: 3};
    seen[2] = m.a.num();
    $display("%0d %0d %0d, %0d %0d", seen[0], seen[1], seen[2], b.a.num(),
        b.a[2]);
  end
endmodule
)",
               "0 0 0, 2 4\n");
  ExpectOutput(R"(module t;
  typedef struct { int a [string]; int n; } d_t;
  d_t m;
  initial begin
    m = '{default: 7};
    m.a["k"] = 1;
    $display("%0d %0d %0d", m.a.num(), m.a["k"], m.a["z"]);
  end
endmodule
)",
               "1 1 7\n");
}

TEST(DefaultOfArrayMemberSim, IsConvertedToTheElementsOfAnAssociativeArray) {
  ExpectOutput(R"(module t;
  typedef struct { byte a [int]; real r [int]; int n; } d_t;
  d_t m;
  initial begin
    m = '{default: 300};
    $display("%0d %0.1f %0d", m.a[1], m.r[1], m.n);
  end
endmodule
)",
               "44 300.0 300\n");
  ExpectOutput(R"(module t;
  typedef struct { byte p; int q; } e_t;
  typedef struct { e_t a [string]; int n; } d_t;
  d_t m;
  e_t e;
  initial begin
    m = '{default: 300};
    e = m.a["x"];
    $display("%0d %0d %0d", e.p, e.q, m.n);
  end
endmodule
)",
               "44 300 300\n");
}

TEST(DefaultOfArrayMemberSim, ReachesAMemberDeclaredWithItAndOneInsideAnother) {
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int a [int]; int n; } d_t;
  d_t x;
  d_t m = '{default: 1};
  int wrong;
  initial begin
    x.q.push_back(4);
    x.a[3] = 4;
    foreach (m.q[i]) if (m.q[i] != 1) wrong++;
    $display("%0d %0d %0d %0d", wrong, m.a.num(), m.a[8], m.n);
  end
endmodule
)",
               "0 0 1 1\n");
  ExpectOutput(R"(module t;
  typedef struct { int q [$]; int a [int]; int n; } d_t;
  typedef struct { d_t in; int k; } o_t;
  o_t x, m;
  int wrong;
  initial begin
    x.in.q.push_back(4);
    x.in.a[3] = 4;
    m = '{default: 1};
    foreach (m.in.q[i]) if (m.in.q[i] != 1) wrong++;
    $display("%0d %0d %0d %0d %0d", wrong, m.in.a.num(), m.in.a[8], m.in.n,
        m.k);
  end
endmodule
)",
               "0 0 1 1 1\n");
}

TEST(AssociativeLiteralOfAMemberSim, GivesItItsEntriesByNameAndByPosition) {
  ExpectOutput(R"(module t;
  typedef struct { int a [string]; int n; } d_t;
  d_t m;
  initial begin
    m = '{a: '{"x": 1, "y": 2}, n: 5};
    $display("%0d %0d %0d", m.a.num(), m.a["x"], m.n);
  end
endmodule
)",
               "2 1 5\n");
  ExpectOutput(R"(module t;
  typedef struct { int a [int]; int n; } d_t;
  d_t m;
  d_t k = '{a: '{7: 1, 9: 2}, n: 6};
  initial begin
    m = '{'{3: 4}, 5};
    $display("%0d %0d %0d, %0d %0d %0d", m.a.num(), m.a[3], m.n, k.a.num(),
        k.a[9], k.n);
  end
endmodule
)",
               "1 4 5, 2 2 6\n");
}

TEST(AssociativeLiteralOfAMemberSim, GivesItADefaultBesideThem) {
  ExpectOutput(R"(module t;
  typedef struct { int a [string]; int n; } d_t;
  d_t m;
  initial begin
    m = '{a: '{"x": 1, default: 9}, n: 5};
    $display("%0d %0d %0d %0d", m.a.num(), m.a["x"], m.a["z"], m.n);
  end
endmodule
)",
               "1 1 9 5\n");
}

TEST(AssociativeLiteralOfAMemberSim, MayBeAnotherAssociativeArray) {
  ExpectOutput(R"(module t;
  typedef struct { int a [string]; int n; } d_t;
  int b [string];
  d_t m;
  initial begin
    b["x"] = 1;
    b["y"] = 2;
    m = '{a: b, n: 5};
    $display("%0d %0d %0d %0d", m.a.num(), m.a["x"], m.a["y"], m.n);
    m.a["z"] = 3;
    b["x"] = 8;
    $display("%0d %0d %0d, %0d", m.a.num(), b["x"], m.a["x"], b.num());
  end
endmodule
)",
               "2 1 2 5\n3 8 1, 2\n");
  ExpectOutput(R"(module t;
  typedef struct { int a [string]; int n; } d_t;
  d_t x, m;
  initial begin
    x.a["x"] = 1;
    x.a["y"] = 2;
    m = '{a: x.a, n: 5};
    x.a.delete("y");
    $display("%0d %0d %0d, %0d %0d", m.a.num(), m.a["y"], m.n, x.a.num(),
        m.a.num());
  end
endmodule
)",
               "2 2 5, 1 2\n");
}

TEST(RealElementsOfAMemberSim, AreGivenByName) {
  ExpectOutput(R"(module t;
  typedef struct { real r [$]; real d []; real a [string]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{r: '{1.5}, d: '{2.5}, a: '{"x": 3.5}, n: 4};
    $display("%0.1f %0.1f %0.1f %0d", m.r[0], m.d[0], m.a["x"], m.n);
  end
endmodule
)",
               "1.5 2.5 3.5 4\n");
  ExpectOutput(R"(module t;
  typedef struct { string s [$]; real r [$]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{s: '{"a", "b"}, r: '{1.5}, n: 3};
    $display("%0d %s %0.1f %0d", m.s.size(), m.s[1], m.r[0], m.n);
  end
endmodule
)",
               "2 b 1.5 3\n");
}

TEST(RealElementsOfAMemberSim, AreGivenByPosition) {
  ExpectOutput(R"(module t;
  typedef struct { real r [$]; real d []; real a [string]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{'{1.5}, '{2.5}, '{"x": 3.5}, 4};
    $display("%0.1f %0.1f %0.1f %0d", m.r[0], m.d[0], m.a["x"], m.n);
  end
endmodule
)",
               "1.5 2.5 3.5 4\n");
}

TEST(RealElementsOfAMemberSim, AreGivenInADeclaration) {
  ExpectOutput(R"(module t;
  typedef struct { shortreal r [$]; realtime d []; byte n; } d_t;
  d_t m = '{r: '{1.5}, d: '{2.5}, n: 4};
  initial $display("%0.1f %0.1f %0d", m.r[0], m.d[0], m.n);
endmodule
)",
               "1.5 2.5 4\n");
}

TEST(DefaultNamedThroughAScopeSim, AnInstancesMemberIsGivenWhole) {
  ExpectOutput(R"(module sub;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  d_t m, w;
endmodule
module t;
  sub x ();
  initial begin
    x.m.p = 8'h25;
    x.w = '{default: x.m.p};
    $display("%0h %0h %0h", x.w.p.a, x.w.p.b, x.w.n);
  end
endmodule
)",
               "2 5 25\n");
}

TEST(DefaultNamedThroughAScopeSim, ABlocksMemberIsGivenWhole) {
  ExpectOutput(R"(module t;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  if (1) begin : g
    d_t m;
  end
  d_t w;
  initial begin
    g.m.p = 8'h25;
    w = '{default: g.m.p};
    $display("%0h %0h %0h", w.p.a, w.p.b, w.n);
  end
endmodule
)",
               "2 5 25\n");
  ExpectOutput(R"(module t;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  for (genvar i = 0; i < 2; i++) begin : g
    d_t m;
  end
  d_t w;
  initial begin
    g[1].m.p = 8'h25;
    w = '{default: g[1].m.p};
    $display("%0h %0h %0h", w.p.a, w.p.b, w.n);
  end
endmodule
)",
               "2 5 25\n");
}

TEST(DefaultNamedThroughAScopeSim,
     AnElementAndAMemberOfTheModuleAreGivenWholeToo) {
  ExpectOutput(R"(module sub;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  p_t k [2];
  d_t w;
endmodule
module t;
  sub x ();
  initial begin
    x.k[1] = 8'h25;
    x.w = '{default: x.k[1]};
    $display("%0h %0h %0h", x.w.p.a, x.w.p.b, x.w.n);
  end
endmodule
)",
               "2 5 25\n");
  ExpectOutput(R"(module t;
  typedef struct packed { bit [3:0] a; bit [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  typedef struct { d_t d; } o_t;
  d_t m [2], w;
  o_t o;
  p_t k [2];
  initial begin
    m[1].p = 8'h25;
    o.d.p = 8'h25;
    w = '{default: m[1].p};
    k = '{default: o.d.p};
    $display("%0h %0h %0h, %0h %0h", w.p.a, w.p.b, w.n, k[1].a, k[1].b);
  end
endmodule
)",
               "2 5 25, 2 5\n");
}

TEST(DefaultOfTheSameDeclarationSim, AnotherInstancesIsNoWholeMember) {
  ExpectOutput(R"(module sub #(parameter W = 4);
  typedef struct packed { logic [W-1:0] a; logic [W-1:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  p_t v;
  d_t m;
endmodule
module t;
  sub #(4) x ();
  sub #(8) y ();
  initial begin
    x.v = 8'h25;
    y.m = '{default: x.v};
    x.m = '{default: x.v};
    $display("%0h %0h %0h, %0h %0h %0h", y.m.p.a, y.m.p.b, y.m.n, x.m.p.a,
        x.m.p.b, x.m.n);
  end
endmodule
)",
               "25 25 25, 2 5 25\n");
}

TEST(DefaultOfTheSameDeclarationSim,
     DISABLED_AnotherSpecializationsIsNoWholeMember) {
  ExpectOutput(R"(class c_t #(int W = 8);
  typedef struct packed { logic [W-1:0] a; logic [W-1:0] b; } p_t;
endclass
module t;
  typedef struct { c_t#(8)::p_t p; int n; } d_t;
  c_t#(4)::p_t v;
  d_t m;
  c_t#(8)::p_t k [2];
  initial begin
    v = 8'h25;
    m = '{default: v};
    k = '{default: v};
    $display("%0h %0h %0h, %0h %0h", m.p.a, m.p.b, m.n, k[1].a, k[1].b);
  end
endmodule
)",
               "25 25 25, 25 25\n");
  ExpectOutput(R"(class c_t #(int W = 8);
  typedef struct packed { logic [W-1:0] a; logic [W-1:0] b; } p_t;
endclass
module t;
  typedef struct { c_t#(4)::p_t p; int n; } d_t;
  c_t#(4)::p_t v;
  d_t m;
  c_t#(4)::p_t k [2];
  initial begin
    v = 8'h25;
    m = '{default: v};
    k = '{default: v};
    $display("%0h %0h %0h, %0h %0h", m.p.a, m.p.b, m.n, k[1].a, k[1].b);
  end
endmodule
)",
               "2 5 25, 2 5\n");
  ExpectOutput(R"(class c_t #(int W = 8);
  typedef struct packed { logic [W-1:0] a; logic [W-1:0] b; } p_t;
endclass
module t;
  typedef struct { c_t#(4)::p_t p; int n; } d_t;
  c_t#(4)::p_t v;
  c_t#(8)::p_t w;
  bit c;
  d_t m, k;
  initial begin
    v = 8'h25;
    w = 16'h1234;
    c = 1;
    m = '{default: c ? v : w};
    c = 0;
    k = '{default: c ? v : w};
    $display("%0h %0h %0h, %0h %0h %0h", m.p.a, m.p.b, m.n, k.p.a, k.p.b, k.n);
  end
endmodule
)",
               "5 5 25, 4 4 1234\n");
}

}  // namespace
