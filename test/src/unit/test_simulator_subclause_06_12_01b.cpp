#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectPrinted(const std::string& src, const std::string& expected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), expected);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(RealConversionSim, ARealStoredInAQueueOfIntRounds) {
  ExpectPrinted(
      "module t;\n"
      "  real x = 2.7;\n"
      "  int q[$], i[$] = '{2.7, -1.5}, c[$] = {0.5, 35.2};\n"
      "  initial begin\n"
      "    q.push_back(x); q.push_front(-1.5); q.insert(1, 35.5);\n"
      "    q[$+1] = 0.5;\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", q[0], q[1], q[2], q[3]);\n"
      "    q[1] = 35.2; q[0] = -x;\n"
      "    $display(\"%.2f %.2f\", q[0], q[1]);\n"
      "    q = '{1.5, -2.5};\n"
      "    $display(\"%.2f %.2f %0d\", q[0], q[1], q.size());\n"
      "    q = {x, q, 1.25};\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", q[0], q[1], q[2], q[3]);\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", i[0], i[1], c[0], c[1]);\n"
      "  end\n"
      "endmodule\n",
      "-2.00 36.00 3.00 1.00\n"
      "-3.00 35.00\n"
      "2.00 -3.00 2\n"
      "3.00 2.00 -3.00 1.00\n"
      "3.00 -2.00 1.00 35.00\n");
}

TEST(RealConversionSim, ARealStoredInADynamicArrayOfIntRounds) {
  ExpectPrinted(
      "module t;\n"
      "  real x = 2.7;\n"
      "  int d[], i[] = '{2.7, -1.5}, c[] = {0.5, 35.2};\n"
      "  initial begin\n"
      "    d = new[3]; d[0] = x; d[2] = -1.5;\n"
      "    $display(\"%.2f %.2f %.2f\", d[0], d[1], d[2]);\n"
      "    d = '{1.5, -2.5};\n"
      "    $display(\"%.2f %.2f %0d\", d[0], d[1], d.size());\n"
      "    d = {x, d, 1.25};\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", d[0], d[1], d[2], d[3]);\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", i[0], i[1], c[0], c[1]);\n"
      "  end\n"
      "endmodule\n",
      "3.00 0.00 -2.00\n"
      "2.00 -3.00 2\n"
      "3.00 2.00 -3.00 1.00\n"
      "3.00 -2.00 1.00 35.00\n");
}

TEST(RealConversionSim, AnIntegerStoredInAQueueOfRealsBecomesReal) {
  ExpectPrinted(
      "module t;\n"
      "  int n = 3;\n"
      "  real q[$], i[$] = '{3, -5}, c[$] = {7, 9};\n"
      "  shortreal s[$], z[$] = '{5};\n"
      "  realtime m[$];\n"
      "  initial begin\n"
      "    q.push_back(n); q.push_front(5); q.insert(1, -7); q[$+1] = 9;\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", q[0] / 2, q[1] / 2, q[2] / 2,\n"
      "             q[3] / 2);\n"
      "    q[1] = 1; q[0] = n;\n"
      "    $display(\"%.2f %.2f\", q[0] / 2, q[1] / 2);\n"
      "    q = '{7, n};\n"
      "    $display(\"%.2f %.2f %0d\", q[0] / 2, q[1] / 2, q.size());\n"
      "    q = {n, q, 11};\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", q[0] / 2, q[1] / 2, q[2] / 2,\n"
      "             q[3] / 2);\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", i[0] / 2, i[1] / 2, c[0] / 2,\n"
      "             c[1] / 2);\n"
      "    s.push_back(n); s.push_front(7); m.push_back(9);\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", s[0] / 2, s[1] / 2, z[0] / 2,\n"
      "             m[0] / 2);\n"
      "  end\n"
      "endmodule\n",
      "2.50 -3.50 1.50 4.50\n"
      "1.50 0.50\n"
      "3.50 1.50 2\n"
      "1.50 3.50 1.50 5.50\n"
      "1.50 -2.50 3.50 4.50\n"
      "3.50 1.50 2.50 4.50\n");
}

TEST(RealConversionSim, AnIntegerStoredInADynamicArrayOfRealsBecomesReal) {
  ExpectPrinted(
      "module t;\n"
      "  typedef real r2_t [2];\n"
      "  int n = 3;\n"
      "  real d[], i[] = '{3, -5};\n"
      "  shortreal s[];\n"
      "  initial begin\n"
      "    d = new[3]; d[0] = n;\n"
      "    $display(\"%.2f %.2f\", d[0] / 2, (d[1] + 1) / 2);\n"
      "    d = new[3](r2_t'{5, 7});\n"
      "    $display(\"%.2f %.2f %.2f\", d[0] / 2, d[1] / 2, (d[2] + 1) / 2);\n"
      "    d = '{9, n};\n"
      "    $display(\"%.2f %.2f %0d\", d[0] / 2, d[1] / 2, d.size());\n"
      "    d = {n, d};\n"
      "    $display(\"%.2f %.2f %.2f\", d[0] / 2, d[1] / 2, d[2] / 2);\n"
      "    s = new[2]; s[1] = n;\n"
      "    $display(\"%.2f %.2f\", (s[0] + 1) / 2, s[1] / 2);\n"
      "    $display(\"%.2f %.2f\", i[0] / 2, i[1] / 2);\n"
      "  end\n"
      "endmodule\n",
      "1.50 0.50\n"
      "2.50 3.50 0.50\n"
      "4.50 1.50 2\n"
      "1.50 4.50 1.50\n"
      "0.50 1.50\n"
      "1.50 -2.50\n");
}

TEST(RealConversionSim, AnElementOfAnotherRealTypeTakesTheQueuesPrecision) {
  ExpectPrinted(
      "module t;\n"
      "  real x = 0.1;\n"
      "  shortreal y = 0.1;\n"
      "  shortreal s[$];\n"
      "  real r[$];\n"
      "  initial begin\n"
      "    s.push_back(x); r.push_back(y);\n"
      "    $display(\"%0d %0d\", s[0] == x, s[0] == y);\n"
      "    $display(\"%0d %0d\", r[0] == x, r[0] == y);\n"
      "    $display(\"%.2f %.2f\", s[0], r[0]);\n"
      "  end\n"
      "endmodule\n",
      "0 1\n"
      "0 1\n"
      "0.10 0.10\n");
}

TEST(RealConversionSim, AnArrayPropertysElementConvertsToItsType) {
  ExpectPrinted(
      "class C #(type T = int);\n"
      "  int q[$] = '{2.7, -1.5};\n"
      "  real r[$] = '{3, 5};\n"
      "  static real u[$] = '{11};\n"
      "  T g[$];\n"
      "  int d[];\n"
      "  real e[];\n"
      "endclass\n"
      "module t;\n"
      "  C #(real) c;\n"
      "  C #(int) k;\n"
      "  initial begin\n"
      "    c = new; k = new;\n"
      "    c.q.push_back(0.5); c.r.push_back(7);\n"
      "    c.g.push_back(9); k.g.push_back(2.7);\n"
      "    c.d = new[1]; c.d[0] = 2.7; c.e = new[1]; c.e[0] = 3;\n"
      "    $display(\"%.2f %.2f %.2f\", c.q[0], c.q[1], c.q[2]);\n"
      "    $display(\"%.2f %.2f %.2f\", c.r[0] / 2, c.r[1] / 2, c.r[2] / 2);\n"
      "    c.q[0] = 35.5; c.r[0] = 1;\n"
      "    $display(\"%.2f %.2f %.2f\", c.q[0], c.r[0] / 2, c.u[0] / 2);\n"
      "    $display(\"%.2f %.2f\", c.g[0] / 2, k.g[0]);\n"
      "    $display(\"%.2f %.2f\", c.d[0], c.e[0] / 2);\n"
      "  end\n"
      "endmodule\n",
      "3.00 -2.00 1.00\n"
      "1.50 2.50 3.50\n"
      "36.00 0.50 5.50\n"
      "4.50 3.00\n"
      "3.00 1.50\n");
}

TEST(RealConversionSim, AStructuresQueueMemberConvertsToItsElementsType) {
  ExpectPrinted(
      "typedef real rt;\n"
      "typedef struct { int q[$]; real r[$]; rt n[]; } st;\n"
      "module t;\n"
      "  st v;\n"
      "  initial begin\n"
      "    v.q.push_back(2.7); v.r.push_back(3);\n"
      "    v.n = new[2]; v.n[0] = 5;\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", v.q[0], v.r[0] / 2, v.n[0] / 2,\n"
      "             (v.n[1] + 1) / 2);\n"
      "    v.q = '{0.5, 35.2}; v.r = '{7};\n"
      "    $display(\"%.2f %.2f %.2f\", v.q[0], v.q[1], v.r[0] / 2);\n"
      "  end\n"
      "endmodule\n",
      "3.00 1.50 2.50 0.50\n"
      "1.00 35.00 3.50\n");
}

TEST(RealConversionSim, AQueueOfAPackageOrABlockConvertsToItsElementsType) {
  ExpectPrinted(
      "package p;\n"
      "  int q[$];\n"
      "  real r[$] = '{3};\n"
      "  shortreal d[] = '{5};\n"
      "endpackage\n"
      "module t;\n"
      "  initial begin\n"
      "    automatic int q[$] = '{2.7};\n"
      "    automatic real r[] = '{3, 5};\n"
      "    real u[$];\n"
      "    p::q.push_back(2.7); p::r.push_back(5);\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", p::q[0], p::r[0] / 2,\n"
      "             p::r[1] / 2, p::d[0] / 2);\n"
      "    q.push_back(-1.5); r[0] = 7; u.push_back(9);\n"
      "    $display(\"%.2f %.2f %.2f %.2f %.2f\", q[0], q[1], r[0] / 2,\n"
      "             r[1] / 2, u[0] / 2);\n"
      "  end\n"
      "endmodule\n",
      "3.00 1.50 2.50 2.50\n"
      "3.00 -2.00 3.50 2.50 4.50\n");
}

TEST(RealConversionSim, AQueueFormalConvertsToItsElementsType) {
  ExpectPrinted(
      "module t;\n"
      "  real r[$] = '{9};\n"
      "  function automatic real last(real a[$], int n);\n"
      "    a.push_back(n);\n"
      "    return a[$] / 2;\n"
      "  endfunction\n"
      "  function automatic real first(real a[$]);\n"
      "    return a[0] / 2;\n"
      "  endfunction\n"
      "  function automatic real sized(real a[]);\n"
      "    return a[0] / 2;\n"
      "  endfunction\n"
      "  function automatic int whole(int a[$]);\n"
      "    a.push_back(2.7);\n"
      "    return a[0] * 10 + a[$];\n"
      "  endfunction\n"
      "  initial begin\n"
      "    $display(\"%.2f %.2f %.2f\", last(r, 3), first('{5}),\n"
      "             sized('{7}));\n"
      "    $display(\"%0d\", whole('{-1.5}));\n"
      "  end\n"
      "endmodule\n",
      "1.50 2.50 3.50\n"
      "-17\n");
}

TEST(RealConversionSim, AQueueHeldByAnotherArrayConvertsToItsElementsType) {
  ExpectPrinted(
      "module t;\n"
      "  int f[2][$], iq[$][$];\n"
      "  real g[2][$] = '{'{3}, '{5}};\n"
      "  real qq[$][$], r[$] = '{2.7};\n"
      "  real aq[string][$] = '{\"x\": '{3}};\n"
      "  initial begin\n"
      "    f[1].push_back(2.7); g[1].push_back(7);\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", f[1][0], g[0][0] / 2,\n"
      "             g[1][0] / 2, g[1][1] / 2);\n"
      "    qq.push_back('{9}); qq[0].push_back(11); aq[\"y\"].push_back(5);\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", qq[0][0] / 2, qq[0][1] / 2,\n"
      "             aq[\"x\"][0] / 2, aq[\"y\"][0] / 2);\n"
      "    iq.push_back({r, 1.5});\n"
      "    $display(\"%.2f %.2f\", iq[0][0], iq[0][1]);\n"
      "  end\n"
      "endmodule\n",
      "3.00 1.50 2.50 3.50\n"
      "4.50 5.50 1.50 2.50\n"
      "3.00 2.00\n");
}

TEST(RealConversionSim, ARealStoredInAQueueOfPackedStructuresRounds) {
  ExpectPrinted(
      "typedef struct packed { logic [3:0] hi; logic [3:0] lo; } ps;\n"
      "module t;\n"
      "  ps q[$];\n"
      "  struct packed { logic [3:0] a; } w[$];\n"
      "  initial begin\n"
      "    q.push_back(35.5); w.push_back(2.7);\n"
      "    $display(\"%0d %0d %0d\", q[0].hi, q[0].lo, w[0].a);\n"
      "  end\n"
      "endmodule\n",
      "2 4 3\n");
}

TEST(RealConversionSim, AnArrayInAConcatenationConvertsElementByElement) {
  ExpectPrinted(
      "module t;\n"
      "  real r[$] = '{2.7, 1.2};\n"
      "  int n[$] = '{3, 5};\n"
      "  int q[$], nq[$];\n"
      "  real w[$], nw[$];\n"
      "  initial begin\n"
      "    q = {r, 5.5}; w = {7, n};\n"
      "    nq <= {r, 0.5}; nw <= {n, 9};\n"
      "    #1;\n"
      "    $display(\"%.2f %.2f %.2f\", q[0], q[1], q[2]);\n"
      "    $display(\"%.2f %.2f %.2f\", w[0] / 2, w[1] / 2, w[2] / 2);\n"
      "    $display(\"%.2f %.2f %.2f\", nq[0], nq[1], nq[2]);\n"
      "    $display(\"%.2f %.2f %.2f\", nw[0] / 2, nw[1] / 2, nw[2] / 2);\n"
      "  end\n"
      "endmodule\n",
      "3.00 1.00 6.00\n"
      "3.50 1.50 2.50\n"
      "3.00 1.00 1.00\n"
      "1.50 2.50 4.50\n");
}

TEST(RealConversionSim, AReturnedArraysElementsConvertToItsType) {
  ExpectPrinted(
      "module t;\n"
      "  typedef real rd_t [];\n"
      "  typedef int iq_t [$];\n"
      "  function automatic rd_t f(); return '{1, 3}; endfunction\n"
      "  function automatic iq_t g(); return '{2.7, -1.5}; endfunction\n"
      "  real d[];\n"
      "  int q[$];\n"
      "  initial begin\n"
      "    d = f(); q = g();\n"
      "    $display(\"%.2f %.2f %.2f %.2f\", d[0] / 2, d[1] / 2, q[0], q[1]);\n"
      "  end\n"
      "endmodule\n",
      "0.50 1.50 3.00 -2.00\n");
}

TEST(RealConversionSim, AnUntypedArrayParameterKeepsWholeStrings) {
  ExpectPrinted(
      "module t;\n"
      "  localparam string A = \"b\", B = \"abcdefgh\";\n"
      "  localparam S [$] = '{A, B};\n"
      "  initial $display(\"[%s] [%s] %0d\", S[0], S[1], S[1] < S[0]);\n"
      "endmodule\n",
      "[b] [abcdefgh] 1\n");
}

TEST(RealConversionSim, AnUntypedArrayParameterKeepsItsValuesType) {
  ExpectPrinted(
      "module t;\n"
      "  localparam P [$] = '{1.5, 2.25};\n"
      "  localparam S [$] = '{string'(\"ab\")};\n"
      "  initial $display(\"%.2f %.2f [%s]\", P[0], P[1], S[0]);\n"
      "endmodule\n",
      "1.50 2.25 [ab]\n");
}

std::string SelectsAssignedBy(const std::string& op) {
  return "module t;\n"
         "  real x = 2.7, n = -1.5, h = 0.5;\n"
         "  int i = 4;\n"
         "  logic [15:0] b, p, u, d;\n"
         "  logic [1:0][3:0] m;\n"
         "  initial begin\n"
         "    b = 0; p = 0; u = 0; d = 0; m = 0;\n"
         "    b[3] " +
         op + " h; b[1] " + op + " 1.4; b[0] " + op +
         " -0.5;\n"
         "    p[7:4] " +
         op + " x; p[11:8] " + op +
         " n;\n"
         "    u[i +: 4] " +
         op + " -2.5; d[7 -: 4] " + op + " 35.5; m[1] " + op +
         " n;\n"
         "    #1 $display(\"%h %h %h %h %h\", b, p, u, d, m);\n"
         "  end\n"
         "endmodule\n";
}

TEST(RealConversionSim, ARealAssignedToASelectOfAVectorRounds) {
  const std::string kRounded = "000b 0e30 00d0 0040 e0\n";
  ExpectPrinted(SelectsAssignedBy("="), kRounded);
  ExpectPrinted(SelectsAssignedBy("<="), kRounded);
}

TEST(RealConversionSim, ARealStoredByAnAssignmentOperatorRounds) {
  ExpectPrinted(
      "module t;\n"
      "  real x = 2.7;\n"
      "  logic [7:0] v = 8'h11;\n"
      "  int a [2] = '{1, 1};\n"
      "  real ra [2] = '{1.5, 1.5};\n"
      "  initial begin\n"
      "    v[7:4] += x; v[3:0] *= 2.5;\n"
      "    a[0] += x; a[1] -= 3.5; ra[1] += 1;\n"
      "    $display(\"%h %0d %0d %.1f\", v, a[0], a[1], ra[1]);\n"
      "  end\n"
      "endmodule\n",
      "43 4 -3 2.5\n");
}

std::string PartsAssignedBy(const std::string& op) {
  return "module t;\n"
         "  class C;\n"
         "    logic [7:0] q = 0;\n"
         "    logic [7:0] a [2] = '{0, 0};\n"
         "  endclass\n"
         "  real x = 2.7, n = -1.5;\n"
         "  logic [7:0] a [2] = '{0, 0};\n"
         "  struct packed { logic [7:0] f; } s = 0;\n"
         "  struct { logic [7:0] g; } u = '{0};\n"
         "  C c = new;\n"
         "  initial begin\n"
         "    a[1][7:4] " +
         op + " x; s.f[3:0] " + op + " x; u.g[7:4] " + op +
         " n;\n"
         "    c.q[3:0] " +
         op + " 0.5; c.a[1][7:4] " + op +
         " n;\n"
         "    #1 $display(\"%h %h %h %h %h\", a[1], s, u.g, c.q, c.a[1]);\n"
         "  end\n"
         "endmodule\n";
}

TEST(RealConversionSim,
     ARealAssignedToPartOfAnElementAMemberOrAPropertyRounds) {
  const std::string kRounded = "30 03 e0 01 e0\n";
  ExpectPrinted(PartsAssignedBy("="), kRounded);
  ExpectPrinted(PartsAssignedBy("<="), kRounded);
}

TEST(RealConversionSim,
     ARealAssignedToPartOfAQueuesOrAnAssociativeElementRounds) {
  ExpectPrinted(
      "module t;\n"
      "  real x = 2.7;\n"
      "  logic [7:0] q[$] = '{8'h00, 8'h00};\n"
      "  logic [7:0] m[int];\n"
      "  initial begin\n"
      "    m[5] = 0;\n"
      "    q[1][7:4] = -2.5; m[5][3:0] = x;\n"
      "    $display(\"%h %h\", q[1], m[5]);\n"
      "  end\n"
      "endmodule\n",
      "d0 03\n");
}

TEST(RealConversionSim, ARealAssignedToACharacterOfAStringRounds) {
  ExpectPrinted(
      "module t;\n"
      "  class C;\n"
      "    string p = \"abcd\";\n"
      "    string a [2] = '{\"abcd\", \"abcd\"};\n"
      "  endclass\n"
      "  real x = 65.5;\n"
      "  string s = \"abcd\", e [2] = '{\"abcd\", \"abcd\"};\n"
      "  string m[int];\n"
      "  struct { string f; } u;\n"
      "  C c = new;\n"
      "  initial begin\n"
      "    m[3] = \"abcd\"; u.f = \"abcd\";\n"
      "    s[0] = 65.4; s[1] = x; s[2] = -190.5; s[3] = 0.4;\n"
      "    e[1][0] = x; m[3][3] = x; u.f[1] = x;\n"
      "    c.p[0] = x; c.p[2] = 0.4; c.p[4] = x; c.a[1][2] = x;\n"
      "    $display(\"%s %s %s %s %s %s\", s, e[1], m[3], u.f, c.p, c.a[1]);\n"
      "    s[2] <= 67.5; s[3] <= 0.4;\n"
      "    #1 $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      "ABAd Bbcd abcB aBcd Bbcd abBd\n"
      "ABDd\n");
}

TEST(RealConversionSim, ARealAssignedToAConcatenationRounds) {
  ExpectPrinted(
      "module t;\n"
      "  real x = 2.7, n = -1.5;\n"
      "  logic [3:0] a, b, c;\n"
      "  logic [7:0] w = 0;\n"
      "  initial begin\n"
      "    {a, b} = x; $display(\"%h%h\", a, b);\n"
      "    {a, {b, c}} = 291.5; $display(\"%h%h%h\", a, b, c);\n"
      "    {w[7:4], a} = -2.5; $display(\"%h%h\", w, a);\n"
      "    {a, {b, c}} <= n; #1 $display(\"%h%h%h\", a, b, c);\n"
      "    {b, w[3:0]} <= 35.5; #1 $display(\"%h%h\", b, w);\n"
      "  end\n"
      "endmodule\n",
      "03\n124\nf0d\nffe\n2f4\n");
}

TEST(RealConversionSim, ARealHeldByAProceduralContinuousAssignmentRounds) {
  ExpectPrinted(
      "module t;\n"
      "  real x = 2.7, n = -1.5;\n"
      "  logic [3:0] a, b, c;\n"
      "  wire [7:0] w;\n"
      "  assign w = 8'h55;\n"
      "  initial begin\n"
      "    force {a, {b, c}} = x; #1 $display(\"%h%h%h\", a, b, c);\n"
      "    x = 291.5; #1 $display(\"%h%h%h\", a, b, c);\n"
      "    release {a, {b, c}};\n"
      "    assign {a, {b, c}} = n; #1 $display(\"%h%h%h\", a, b, c);\n"
      "    n = 35.5; #1 $display(\"%h%h%h\", a, b, c);\n"
      "    deassign {a, {b, c}};\n"
      "    force w[7:4] = x; #1 $display(\"%h\", w);\n"
      "    x = -2.5; #1 $display(\"%h\", w);\n"
      "    release w[7:4]; #1 $display(\"%h\", w);\n"
      "  end\n"
      "endmodule\n",
      "003\n124\nffe\n024\n45\nd5\n55\n");
}

TEST(RealConversionSim,
     ARealContinuouslyAssignedToSelectsAndConcatenationsRounds) {
  ExpectPrinted(
      "module t;\n"
      "  real r = 2.7;\n"
      "  shortreal q = 18.5;\n"
      "  wire [7:0] s;\n"
      "  wire [1:0] o;\n"
      "  wire [3:0] a, b, c, g, h;\n"
      "  logic [7:0] v, u;\n"
      "  logic [3:0] d, e;\n"
      "  assign s[7:4] = r;\n"
      "  assign s[3 -: 4] = -1.5;\n"
      "  assign o[0] = 0.5;\n"
      "  assign o[1] = -0.5;\n"
      "  assign v[7:4] = r;\n"
      "  assign v[3:0] = 1.5;\n"
      "  assign u[4 +: 4] = r;\n"
      "  assign u[0] = 0.5;\n"
      "  assign {a, {b, c}} = r;\n"
      "  assign {d, e} = -2.5;\n"
      "  assign {g, h} = q;\n"
      "  task show;\n"
      "    $display(\"%h %b %h %h%b %h%h%h %h%h %h%h\", s, o, v, u[7:4],\n"
      "             u[0], a, b, c, d, e, g, h);\n"
      "  endtask\n"
      "  initial begin\n"
      "    #1 show;\n"
      "    r = 291.5; q = -1.5; #1 show;\n"
      "    r = -1.5; #1 show;\n"
      "  end\n"
      "endmodule\n",
      "3e 11 32 31 003 fd 13\n"
      "4e 11 42 41 124 fd fe\n"
      "ee 11 e2 e1 ffe fd fe\n");
}

TEST(RealConversionSim, ARealBeyond64BitsOfAConcatenationFillsWithItsSign) {
  ExpectPrinted(
      "module t;\n"
      "  real r = -1.5;\n"
      "  wire [7:0] a;\n"
      "  wire [63:0] b;\n"
      "  assign {a, b} = r;\n"
      "  initial begin\n"
      "    #1 $display(\"%h %h\", a, b);\n"
      "    r = 2.7; #1 $display(\"%h %h\", a, b);\n"
      "  end\n"
      "endmodule\n",
      "ff fffffffffffffffe\n"
      "00 0000000000000003\n");
}

TEST(RealConversionSim, ARealDrivenOntoAnIntegralNetRoundsAndARealNetKeepsIt) {
  ExpectPrinted(
      "module child(input wire [7:0] p, output wire [7:0] o);\n"
      "  assign o = p;\n"
      "endmodule\n"
      "module t;\n"
      "  nettype real real_net;\n"
      "  real r = 2.7;\n"
      "  wire [7:0] w, o;\n"
      "  wire signed [7:0] j = -2.5;\n"
      "  wire [7:0] n [2];\n"
      "  real_net m;\n"
      "  assign w = r;\n"
      "  assign m = r;\n"
      "  assign n = '{1.5, r};\n"
      "  child u(r, o);\n"
      "  task show;\n"
      "    $display(\"%0d %0d %0d %0d %0d %.1f\", w, j, n[0], n[1], o, m);\n"
      "  endtask\n"
      "  initial begin\n"
      "    #1 show;\n"
      "    r = 35.5; #1 show;\n"
      "    r = -1.5; #1 show;\n"
      "  end\n"
      "endmodule\n",
      "3 -3 2 3 3 2.7\n"
      "36 -3 2 36 36 35.5\n"
      "254 -3 2 254 254 -1.5\n");
}

TEST(RealConversionSim, ARealThatRoundsToZeroTakesTheFallingDelayOfANet) {
  ExpectPrinted(
      "module t;\n"
      "  real r = 2.7;\n"
      "  wire [7:0] w;\n"
      "  wire [3:0] a, b;\n"
      "  assign #(3, 7) w = r;\n"
      "  assign #(3, 7) {a, b} = r;\n"
      "  initial begin\n"
      "    #10 $display(\"%0d %0d %0d\", w, a, b);\n"
      "    r = 0.3;\n"
      "    #5 $display(\"%0d %0d %0d\", w, a, b);\n"
      "    #3 $display(\"%0d %0d %0d\", w, a, b);\n"
      "  end\n"
      "endmodule\n",
      "3 0 3\n"
      "3 0 3\n"
      "0 0 0\n");
}

TEST(RealConversionSim, ARealThatChangesWithinAModulePathDelayRounds) {
  ExpectPrinted(
      "module t(input [7:0] a, output [7:0] q, output real r);\n"
      "  assign q = a * 1.25;\n"
      "  assign r = a * 1.25;\n"
      "  specify\n"
      "    (a *> q, r) = 5;\n"
      "  endspecify\n"
      "  initial begin\n"
      "    force a = 0;\n"
      "    #20 force a = 2;\n"
      "    #2 force a = 3;\n"
      "    #4 $display(\"%0d %0.2f\", q, r);\n"
      "    #2 $display(\"%0d %0.2f\", q, r);\n"
      "  end\n"
      "endmodule\n",
      "0 0.00\n4 3.75\n");
}

struct ClockedSignal {
  std::string_view declared;
  std::string_view bound;
  std::string_view shown;
};

TEST(RealConversionSim, ARealDrivenThroughAClockvarRounds) {
  constexpr ClockedSignal kSignals[] = {
      {.declared = "logic signed [7:0] o;", .bound = "output o", .shown = "o"},
      {.declared = "int o;", .bound = "inout o", .shown = "o"},
      {.declared = "struct { int n; logic signed [7:0] f; } s;",
       .bound = "output o = s.f",
       .shown = "s.f"},
      {.declared = "byte a[2];", .bound = "output o = a[1]", .shown = "a[1]"}};
  for (const ClockedSignal& driven : kSignals) {
    for (const std::string_view kDelay : {"", "##1"}) {
      const std::string kSrc = std::format(
          "module t;\n"
          "  logic clk = 0;\n"
          "  {0}\n"
          "  real x = 35.5;\n"
          "  clocking cb @(posedge clk); {1}; endclocking\n"
          "  initial repeat (40) #5 clk = ~clk;\n"
          "  task show(); @(cb); #1 $write(\"%0d \", {2}); @(cb); endtask\n"
          "  initial begin\n"
          "    @(cb);\n"
          "    cb.o <= {3} 2.7; show();\n"
          "    cb.o <= {3} 2.5; show();\n"
          "    cb.o <= {3} -2.5; show();\n"
          "    cb.o <= {3} -1.2; show();\n"
          "    cb.o <= {3} 0.4; show();\n"
          "    cb.o <= {3} x; show();\n"
          "  end\n"
          "endmodule\n",
          driven.declared, driven.bound, driven.shown, kDelay);
      SCOPED_TRACE(kSrc);
      ExpectPrinted(kSrc, "3 3 -3 -1 0 36 ");
    }
  }
}

TEST(RealConversionSim, ARealDrivenToBitsOfAClockvarRounds) {
  ExpectPrinted(
      "module t;\n"
      "  logic clk = 0;\n"
      "  logic [7:0] o = 0;\n"
      "  clocking cb @(posedge clk); output o; endclocking\n"
      "  task show();\n"
      "    #1 clk = 1; #1 $display(\"%h\", o); clk = 0;\n"
      "  endtask\n"
      "  initial begin\n"
      "    cb.o[6:3] <= 2.7; show();\n"
      "    cb.o[0] <= 0.5; show();\n"
      "    cb.o[6:3] <= -1.5; show();\n"
      "  end\n"
      "endmodule\n",
      "18\n19\n71\n");
}

TEST(RealConversionSim, AnIntegerDrivenToARealClockvarIsThatReal) {
  ExpectPrinted(
      "module t;\n"
      "  logic clk = 0;\n"
      "  real r;\n"
      "  shortreal q;\n"
      "  struct { int n; real f; } s;\n"
      "  clocking cb @(posedge clk); output r, q, o = s.f; endclocking\n"
      "  task show();\n"
      "    #1 clk = 1; #1 $display(\"%0.2f %0.2f %0.2f\", r, q, s.f);\n"
      "    clk = 0;\n"
      "  endtask\n"
      "  initial begin\n"
      "    cb.r <= 3; cb.q <= 64'h1_0000_0000; cb.o <= -8'sd2; show();\n"
      "    cb.r <= 4'b1x01; cb.q <= 0.25; cb.o <= 2.25; show();\n"
      "  end\n"
      "endmodule\n",
      "3.00 4294967296.00 -2.00\n9.00 0.25 2.25\n");
}

TEST(RealConversionSim, ARealClockvarReadsAsTheRealItSampled) {
  ExpectPrinted(
      "module t;\n"
      "  logic clk = 0;\n"
      "  real r = 1.5;\n"
      "  shortreal q = 0.25;\n"
      "  int n, seen = 0;\n"
      "  clocking cb @(posedge clk); input r; inout q; endclocking\n"
      "  always @(cb.r) seen++;\n"
      "  initial begin\n"
      "    #1 clk = 1;\n"
      "    #1 n = cb.r;\n"
      "    $display(\"%0.2f %0.2f %0.2f %0d\", cb.r, cb.q, cb.r + 1, n);\n"
      "    clk = 0; seen = 0;\n"
      "    #1 clk = 1;\n"
      "    #1 $display(\"%0d\", seen);\n"
      "    clk = 0; r = -2.5;\n"
      "    #1 clk = 1;\n"
      "    #1 n = cb.r;\n"
      "    $display(\"%0d %0.2f %0d\", seen, cb.r, n);\n"
      "  end\n"
      "endmodule\n",
      "1.50 0.25 2.50 2\n0\n1 -2.50 -3\n");
}

}  // namespace
