#include <gtest/gtest.h>

#include <string>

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

TEST(RealConversionSim, AnUntypedArrayParameterKeepsItsValuesType) {
  ExpectPrinted(
      "module t;\n"
      "  localparam P [$] = '{1.5, 2.25};\n"
      "  localparam S [$] = '{string'(\"ab\")};\n"
      "  initial $display(\"%.2f %.2f [%s]\", P[0], P[1], S[0]);\n"
      "endmodule\n",
      "1.50 2.25 [ab]\n");
}

}  // namespace
