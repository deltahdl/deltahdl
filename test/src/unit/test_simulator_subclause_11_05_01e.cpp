#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>
#include <utility>

#include "fixture_simulator.h"
#include "helpers_array_method_places.h"

using namespace delta;

namespace {

TEST(ParameterSelectSim, OutOfRangeSelectOfAFourStateParameterReadsX) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  parameter logic [7:0] P = 8'hFF;\n"
      "  localparam logic Q = P[9];\n"
      "  localparam logic [3:0] R = P[9:6];\n"
      "  parameter logic [127:0] W = {64'h1, 64'hFFFF_FFFF_FFFF_FFFF};\n"
      "  localparam logic [63:0] L = W[63:0];\n"
      "  initial $display(\"%b %b %h\", Q, R, L);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "x xx11 ffffffffffffffff\n");
}

TEST(SelectAddressSim, IndexWiderThanSixtyFourBitsIsOutOfBounds) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [7:0] v = 8'hFF;\n"
      "  logic [64:0] i = {1'b1, 64'd3};\n"
      "  logic [63:0] j = 64'h8000_0000_0000_0003;\n"
      "  logic signed [64:0] k = -65'sd1;\n"
      "  logic signed [64:0] m = {2'b01, 63'd3};\n"
      "  logic [64:0] n = 65'd3;\n"
      "  initial begin\n"
      "    $display(\"%b %b %b %b %b %b\", v[i], v[j], v[k], v[m], v[n],\n"
      "             v[i +: 2]);\n"
      "    v[i] = 1'b0;\n"
      "    $display(\"%h\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "x x x x 1 xx\nff\n");
}

TEST(SelfDeterminedSelectSim,
     EachSelectExpressionKeepsItsOwnWidthWhenReadAndWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module m;\n"
                "  logic [7:0] v = 8'b1000_0001;\n"
                "  logic [1:0] i = 3, j = 1;\n"
                "  logic [2:0] u = 0;\n"
                "  logic [15:0] r;\n"
                "  logic signed [15:0] sr;\n"
                "  logic [7:0] w;\n"
                "  wire c = v[i + j];\n"
                "  wire [1:0] c2 = v[i + j +: 2];\n"
                "  initial begin\n"
                "    #1;\n"
                "    $display(\"%b %b %b %b %b\", v[i + j], v[i + j +: 2],\n"
                "             v[i + j + 2'd1 -: 2], c, c2);\n"
                "    r = v[i + j] + 16'd0;\n"
                "    sr = v[u - 1'b1] + 16'sd0;\n"
                "    $display(\"%0d %0d\", r, sr);\n"
                "    w = 0; w[i + j] = 1; $write(\"%b \", w);\n"
                "    w = 0; w[i + j +: 2] = 2'b11; $write(\"%b \", w);\n"
                "    w = 0; w[i + j + 2'd1 -: 2] = 2'b11; $write(\"%b \", w);\n"
                "    w = 0; w[i + j] <= 1; #1 $display(\"%b\", w);\n"
                "  end\n"
                "endmodule\n",
                f),
            "1 01 01 1 01\n1 1\n00000001 00000011 00000011 00000001\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelfDeterminedSelectSim, ConstantSelectExpressionsKeepTheirOwnWidth) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  localparam logic [1:0] A = 3, B = 1, W1 = 3, W2 = 3;\n"
          "  localparam logic [7:0] PV = 8'b1000_0001;\n"
          "  localparam logic [1:0] L1 = PV[A + B +: 2];\n"
          "  localparam logic [7:0] L2 = PV[A + B];\n"
          "  localparam int L3 = $bits(PV[A + B : 0]);\n"
          "  localparam int L4 = $bits(PV[0 +: W1 + W2]);\n"
          "  logic [7:0] v = PV;\n"
          "  initial\n"
          "    $display(\"%b %b %0d %0d %0d %0d %b %b\", L1, L2, L3, L4,\n"
          "             $bits(v[A + B : 0]), $bits(v[0 +: W1 + W2]),\n"
          "             v[A + B : 0], v[0 +: W1 + W2]);\n"
          "endmodule\n",
          f),
      "01 00000001 1 2 1 2 1 01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, TheBitAddressingExamplesGiveTheirBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  logic [31:0] a_vect = 32'h12345678;\n"
          "  logic [0:31] b_vect = 32'h12345678;\n"
          "  logic [63:0] dword = 64'h0123456789abcdef;\n"
          "  integer sel = 2;\n"
          "  logic [7:0] vect;\n"
          "  bit [7:0] bv = 8'hff;\n"
          "  logic [3:0] addr;\n"
          "  initial begin\n"
          "    $display(\"%h %h %h %h %h\", a_vect[0 +: 8], a_vect[15 -: 8],\n"
          "             b_vect[0 +: 8], b_vect[15 -: 8], dword[8*sel +: 8]);\n"
          "    vect = 4;\n"
          "    addr = 2; $write(\"%b \", vect[addr]);\n"
          "    addr = 9; $write(\"%b \", vect[addr]);\n"
          "    addr = 0; $write(\"%b \", vect[addr]);\n"
          "    addr = 3; $write(\"%b \", vect[addr]);\n"
          "    addr = 7; $display(\"%b\", vect[addr]);\n"
          "    $write(\"%b %b \", vect[3:0], vect[5:1]);\n"
          "    $write(\"%b %b \", vect[1'bx + 1], vect[1'bz]);\n"
          "    addr = 4'b0x10; $write(\"%b %b \", vect[addr], bv[addr]);\n"
          "    addr = 4'b001z; $display(\"%b %b\", vect[addr], bv[addr]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "78 56 12 34 ab\n1 x 0 0 0\n0100 00010 x x x 0 x 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AnElementOfAFixedArrayOfQueuesKeepsItsDeclaredRange) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  logic [0:1] pa [2][$];\n"
                 "endpackage\n"
                 "module m;\n"
                 "  logic [0:1] fa [2][$];\n"
                 "  logic [0:1] da [2][];\n"
                 "  function automatic string f(logic [0:1] a [2][$]);\n"
                 "    return $sformatf(\"%b%b\", a[1][0][0], a[1][0][1]);\n"
                 "  endfunction\n"
                 "  initial begin\n"
                 "    fa[1].push_back(2'b10);\n"
                 "    p::pa[1].push_back(2'b10);\n"
                 "    da[1] = new[1];\n"
                 "    da[1][0] = 2'b10;\n"
                 "    $display(\"%b%b %b%b %b%b %s\", fa[1][0][0], "
                 "fa[1][0][1],\n"
                 "             p::pa[1][0][0], p::pa[1][0][1], "
                 "da[1][0][0],\n"
                 "             da[1][0][1], f(fa));\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "10 10 10 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AWriteToASelectOfAnElementOfAFixedArrayOfQueuesLands) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  logic [7:0] pv [2][$];\n"
          "endpackage\n"
          "class C;\n"
          "  logic [7:0] cv [2][$];\n"
          "endclass\n"
          "module m;\n"
          "  logic [7:0] fv [2][$];\n"
          "  logic [0:3] fu [2][];\n"
          "  int fi [2][$];\n"
          "  C c = new;\n"
          "  initial begin\n"
          "    fv[1].push_back(0);\n"
          "    fu[1] = new[1];\n"
          "    fu[1][0] = 0;\n"
          "    fi[1].push_back(0);\n"
          "    p::pv[1].push_back(0);\n"
          "    c.cv[1].push_back(0);\n"
          "    fv[1][0][7:4] = 4'hA;\n"
          "    fu[1][0][0+:2] = 2'b10;\n"
          "    fi[1][0][3] = 1'b1;\n"
          "    fi[1][0][5:4] |= 2'b11;\n"
          "    p::pv[1][0][2] = 1'b1;\n"
          "    c.cv[1][0][6] = 1'b1;\n"
          "    $display(\"%h %b %0d %h %h\", fv[1][0], fu[1][0], fi[1][0],\n"
          "             p::pv[1][0], c.cv[1][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "a0 1000 56 04 40\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim,
     AClassPropertysSelectFollowsTheRangeItsTypeIsWrittenWith) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  typedef logic [0:3] t4;\n"
          "  t4 v;\n"
          "  t4 fx [2];\n"
          "  t4 q [$];\n"
          "  t4 a [int];\n"
          "  t4 [1:0] w;\n"
          "endclass\n"
          "class P #(int W = 3, type U = logic [0:3]);\n"
          "  typedef logic [0:W-1] tu;\n"
          "  logic [0:W-1] v;\n"
          "  logic [0:W-1] fx [2];\n"
          "  tu q [$];\n"
          "  tu fa [2][$];\n"
          "  U t;\n"
          "endclass\n"
          "module m;\n"
          "  C c = new;\n"
          "  P #(2) p = new;\n"
          "  P d = new;\n"
          "  P #(2, logic [1:4]) r = new;\n"
          "  initial begin\n"
          "    c.v = 4'b1000; c.fx[1] = 4'b0100; c.q.push_back(4'b0010);\n"
          "    c.a[5] = 4'b0001; c.w = 8'b0100_0000;\n"
          "    p.v = 2'b10; p.fx[1] = 2'b01; p.q.push_back(2'b10);\n"
          "    p.fa[1].push_back(2'b01); d.v = 3'b001; d.t = 4'b1000;\n"
          "    r.t = 4'b0100;\n"
          "    $display(\"%b%b%b%b%b %b%b%b%b %b %b%b\", c.v[0], c.fx[1][1],\n"
          "             c.q[0][2], c.a[5][3], c.w[1][1], p.v[0], p.fx[1][1],\n"
          "             p.q[0][0], p.fa[1][0][1], d.v[2], d.t[0], r.t[2]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "11111 1111 1 11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AClassPropertysSelectFollowsItsRangeHoweverItIsReached) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package pk;\n"
          "  class K;\n"
          "    typedef logic [0:3] t4;\n"
          "    t4 v;\n"
          "    static t4 s;\n"
          "  endclass\n"
          "endpackage\n"
          "class O;\n"
          "  class I;\n"
          "    typedef logic [0:3] t4;\n"
          "    t4 v;\n"
          "  endclass\n"
          "  I i = new;\n"
          "endclass\n"
          "class P #(int W = 3);\n"
          "  typedef logic [0:W-1] tu;\n"
          "  tu v;\n"
          "  static tu s;\n"
          "  function bit b0(); return this.v[0]; endfunction\n"
          "endclass\n"
          "class E extends P #(2);\n"
          "  function bit e0(); return super.v[0]; endfunction\n"
          "endclass\n"
          "typedef P #(2) P2;\n"
          "class H;\n"
          "  P2 o = new;\n"
          "endclass\n"
          "module m;\n"
          "  pk::K k = new;\n"
          "  O o = new;\n"
          "  E e = new;\n"
          "  H h = new;\n"
          "  initial begin\n"
          "    k.v = 4'b1000; pk::K::s = 4'b1000; o.i.v = 4'b1000;\n"
          "    e.v = 2'b10; h.o.v = 2'b10; P2::s = 2'b10;\n"
          "    $display(\"%b%b%b %b%b%b%b%b\", k.v[0], pk::K::s[0], o.i.v[0],\n"
          "             e.v[0], e.b0(), e.e0(), h.o.v[0], P2::s[0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "111 11111\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AWriteThroughAClassPropertysSelectFollowsItsRange) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  typedef logic [0:3] t4;\n"
          "  t4 v;\n"
          "  t4 fx [2];\n"
          "  t4 q [$];\n"
          "  t4 a [int];\n"
          "endclass\n"
          "class P #(int W = 3);\n"
          "  typedef logic [0:W-1] tu;\n"
          "  logic [0:W-1] v;\n"
          "  logic [0:W-1] fx [2];\n"
          "  tu q [$];\n"
          "  tu fa [2][$];\n"
          "  static tu s;\n"
          "  function void set1(); v[1] = 1'b1; endfunction\n"
          "endclass\n"
          "class E extends P #(2);\n"
          "endclass\n"
          "module m;\n"
          "  C c = new;\n"
          "  P #(2) p = new;\n"
          "  P d = new;\n"
          "  E e = new;\n"
          "  initial begin\n"
          "    c.v = 0; c.fx[1] = 0; c.q.push_back(0); c.a[5] = 0;\n"
          "    p.v = 0; p.fx[1] = 0; p.q.push_back(0); p.fa[1].push_back(0);\n"
          "    P#(2)::s = 0; d.v = 0; e.v = 0;\n"
          "    c.v[0] = 1'b1; c.fx[1][1] = 1'b1; c.q[0][2+:2] = 2'b11;\n"
          "    c.a[5][0:1] = 2'b11; p.v[1] = 1'b1; p.fx[1][0] = 1'b1;\n"
          "    p.q[0][1] = 1'b1; p.fa[1][0][0] = 1'b1; P#(2)::s[1] = 1'b1;\n"
          "    d.v[0+:2] = 2'b11; e.set1();\n"
          "    $display(\"%b %b %b %b %b %b %b %b %b %b %b\", c.v, c.fx[1],\n"
          "             c.q[0], c.a[5], p.v, p.fx[1], p.q[0], p.fa[1][0],\n"
          "             P#(2)::s, d.v, e.v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1000 0100 0011 1100 01 10 01 10 01 110 01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AClassPropertysSelectFollowsAScopedOrUnpackedTypedef) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package pk;\n"
          "  typedef logic [0:3] t4;\n"
          "endpackage\n"
          "typedef logic [1:4] m4;\n"
          "class C #(type T = pk::t4);\n"
          "  typedef logic [0:3] arr_t [2];\n"
          "  pk::t4 v;\n"
          "  T t;\n"
          "  arr_t a;\n"
          "  arr_t q [$];\n"
          "endclass\n"
          "module m;\n"
          "  C c = new;\n"
          "  C #(m4) d = new;\n"
          "  initial begin\n"
          "    c.v = 4'b1000; c.t = 4'b1000; d.t = 4'b0100; c.a[1] = 4'b1000;\n"
          "    c.q.push_back('{4'b0010, 4'b0001});\n"
          "    $write(\"%b%b%b%b \", c.v[0], c.t[0], d.t[2], c.a[1][0]);\n"
          "    c.a[1][3] = 1'b1; c.v[2+:2] = 2'b11; d.t[4] = 1'b1;\n"
          "    $display(\"%b %b %b %b\", c.a[1], c.v, d.t, c.q[0][1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1111 1001 1011 0101 0001\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AWriteThroughAClassPropertysSelectsReachesEachElement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B;\n"
          "  typedef logic [0:3] t4;\n"
          "  logic [1:0][0:3] x;\n"
          "  t4 [1:0] w;\n"
          "  static logic [1:0][0:3] sx;\n"
          "  t4 [1:0] fw [2];\n"
          "  function void m1(); x[0][1] = 1'b1; this.w[0][2] = 1'b1; "
          "endfunction\n"
          "endclass\n"
          "class D extends B;\n"
          "  function void m2(); super.x[1][3] = 1'b1; endfunction\n"
          "endclass\n"
          "class P #(int W = 3);\n"
          "  logic [1:0][0:W-1] v;\n"
          "endclass\n"
          "module m;\n"
          "  B b = new;\n"
          "  D d = new;\n"
          "  P #(2) p = new;\n"
          "  initial begin\n"
          "    b.x = 0; b.w = 0; B::sx = 0; b.fw[1] = 0; p.v = 0;\n"
          "    b.x[1][0] = 1'b1; b.w[1][1] = 1'b1; B::sx[1][3] = 1'b1;\n"
          "    b.fw[1][1][2] = 1'b1; b.x[0][2+:2] = 2'b11; p.v[1][1] = 1'b1;\n"
          "    $display(\"%b %b %b %b %b\", b.x, b.w, B::sx, b.fw[1], p.v);\n"
          "    b.x = 0; b.w = 0; b.m1();\n"
          "    d.x = 0; d.m2(); d.x[0][0] = 1'b1; d.w = 0; d.w[1] = 4'b0110;\n"
          "    $display(\"%b %b %b %b\", b.x, b.w, d.x, d.w);\n"
          "  end\n"
          "endmodule\n",
          f),
      "10000011 01000000 00010000 00100000 0100\n"
      "00000100 00000010 00011000 01100000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AnElementOfAnArrayInAnArrayKeepsItsDeclaredRange) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [8:1] qq [$][$];\n"
                 "  logic [1:8] dd [][];\n"
                 "  logic [8:1] qd [$][];\n"
                 "  int i = 0, n = 9;\n"
                 "  initial begin\n"
                 "    qq.push_back('{8'h92});\n"
                 "    dd = new[1]; dd[0] = new[2]; dd[0][1] = 8'h92;\n"
                 "    qd.push_back('{8'h00, 8'h92});\n"
                 "    $display(\"%b%b %h%h %b%b\", qq[0][0][8], qq[0][0][1], "
                 "qq[0][0][8:5],\n"
                 "             qq[0][0][4-:4], qq[0][0][i], qq[0][0][n]);\n"
                 "    $display(\"%b%b %h%h %b%b\", dd[0][1][1], dd[0][1][8], "
                 "dd[0][1][1:4],\n"
                 "             dd[0][1][5+:4], dd[0][1][i], dd[0][1][n]);\n"
                 "    $display(\"%b%b %h%h\", qd[0][1][8], qd[0][1][1], "
                 "qd[0][1][8:5],\n"
                 "             qd[0][1][4:1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "10 92 xx\n10 92 xx\n10 92\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AWriteToASelectOfAnElementOfAnArrayInAnArrayLands) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [8:1] qq [$][$];\n"
                       "  logic [1:8] dd [][];\n"
                       "  int i = 0, n = 9;\n"
                       "  initial begin\n"
                       "    qq.push_back('{8'h00});\n"
                       "    dd = new[1]; dd[0] = new[2]; dd[0][1] = 8'h00;\n"
                       "    qq[0][0][8] = 1'b1; dd[0][1][1] = 1'b1;\n"
                       "    $write(\"%h %h \", qq[0][0], dd[0][1]);\n"
                       "    qq[0][0][1] = 1'b1; dd[0][1][8] = 1'b1;\n"
                       "    $write(\"%h %h \", qq[0][0], dd[0][1]);\n"
                       "    qq[0][0][i] = 1'b1; dd[0][1][i] = 1'b1;\n"
                       "    qq[0][0][n] = 1'b1; dd[0][1][n] = 1'b1;\n"
                       "    qq[0][0][5:4] = 2'b10; dd[0][1][4+:2] = 2'b10;\n"
                       "    $display(\"%h %h\", qq[0][0], dd[0][1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "80 80 81 81 91 91\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AnElementOfAFixedArrayInAnArrayKeepsItsDeclaredRange) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  logic [8:1] qf [$][2];\n"
          "  logic [1:8] df [][2][2];\n"
          "  logic [8:1] af [int][2];\n"
          "  logic [8:1] aq [int][$];\n"
          "  logic [8:1] fq [2][$][$];\n"
          "  initial begin\n"
          "    qf.push_back('{8'h00, 8'h92});\n"
          "    df = new[1]; df[0][1][0] = 8'h92;\n"
          "    af[3][1] = 8'h92;\n"
          "    aq[3].push_back(8'h92);\n"
          "    fq[1].push_back('{8'h92});\n"
          "    $display(\"%b%b %b%b %b%b %b%b %b%b\", qf[0][1][8], "
          "qf[0][1][1],\n"
          "             df[0][1][0][1], df[0][1][0][8], af[3][1][8], "
          "af[3][1][1],\n"
          "             aq[3][0][8], aq[3][0][1], fq[1][0][0][8], "
          "fq[1][0][0][1]);\n"
          "    qf[0][1][1] = 1'b1; df[0][1][0][8] = 1'b1; af[3][1][1] = 1'b1;\n"
          "    aq[3][0][1] = 1'b1; fq[1][0][0][1] = 1'b1;\n"
          "    $display(\"%h %h %h %h %h\", qf[0][1], df[0][1][0], af[3][1], "
          "aq[3][0],\n"
          "             fq[1][0][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "10 10 10 10 10\n93 93 93 93 93\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, EachPackedDimensionOfANestedElementIsSelectedInTurn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [2:1][8:1] qq [$][$];\n"
                       "  logic [2:1][8:1] aa [int][int];\n"
                       "  initial begin\n"
                       "    qq.push_back('{16'h9234});\n"
                       "    aa[1][2] = 16'h9234;\n"
                       "    $display(\"%h %h %b%b %h %b%b\", qq[0][0][2], "
                       "qq[0][0][1], qq[0][0][2][8],\n"
                       "             qq[0][0][2][1], aa[1][2][2], "
                       "aa[1][2][2][8], aa[1][2][2][1]);\n"
                       "    qq[0][0][2][1] = 1'b1; aa[1][2][2][1] = 1'b1;\n"
                       "    $write(\"%h %h \", qq[0][0], aa[1][2]);\n"
                       "    qq[0][0][1] = 8'h56; aa[1][2][1] = 8'h56;\n"
                       "    $display(\"%h %h\", qq[0][0], aa[1][2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "92 34 10 92 10\n9334 9334 9356 9356\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, ANestedElementOfAPropertyOrArgumentKeepsItsRange) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  logic [8:1] qq [$][$];\n"
          "  logic [1:8] qf [$][2];\n"
          "  logic [8:1] aa [int][int];\n"
          "  function void put();\n"
          "    qq[0][0][1] = 1'b1; qf[0][1][8] = 1'b1; aa[1][2][1] = 1'b1;\n"
          "  endfunction\n"
          "  function string get();\n"
          "    return $sformatf(\"%b%b%b\", qq[0][0][8], qf[0][1][1], "
          "aa[1][2][8]);\n"
          "  endfunction\n"
          "endclass\n"
          "module t;\n"
          "  C c = new;\n"
          "  logic [8:1] q [$][$];\n"
          "  function automatic string f(logic [8:1] a [$][$]);\n"
          "    return $sformatf(\"%b%b\", a[0][0][8], a[0][0][1]);\n"
          "  endfunction\n"
          "  initial begin\n"
          "    c.qq.push_back('{8'h92}); c.qf.push_back('{8'h00, 8'h92});\n"
          "    c.aa[1][2] = 8'h92;\n"
          "    q.push_back('{8'h92});\n"
          "    $display(\"%b%b %b%b %b%b %s %s\", c.qq[0][0][8], "
          "c.qq[0][0][1],\n"
          "             c.qf[0][1][1], c.qf[0][1][8], c.aa[1][2][8], "
          "c.aa[1][2][1],\n"
          "             c.get(), f(q));\n"
          "    c.put();\n"
          "    $write(\"%h %h %h \", c.qq[0][0], c.qf[0][1], c.aa[1][2]);\n"
          "    c.qq[0][0][8:7] = 2'b01; c.qf[0][1][1:2] = 2'b01;\n"
          "    c.aa[1][2][8:7] = 2'b01;\n"
          "    $display(\"%h %h %h\", c.qq[0][0], c.qf[0][1], c.aa[1][2]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "10 10 10 111 10\n93 93 93 53 53 53\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AStructuresAssociativeMemberIsWrittenInItsDeclaredBits) {
  for (const char* owner : {"s.", "h.s."}) {
    SimFixture f;
    const std::string kSrc = EveryMarkReplaced(
        "typedef logic [1:8] up_t;\n"
        "typedef struct {\n"
        "  logic [8:1] d [int];\n"
        "  up_t u [string];\n"
        "  logic [2:1][4:1] w [int];\n"
        "} s_t;\n"
        "class C;\n"
        "  s_t s;\n"
        "endclass\n"
        "module t;\n"
        "  s_t s;\n"
        "  C h = new;\n"
        "  int o = 0, n = 9;\n"
        "  function automatic void show();\n"
        "    $write(\"%h%h%h \", @d[3], @u[\"k\"], @w[3]);\n"
        "  endfunction\n"
        "  initial begin\n"
        "    @d[3] = 8'h00; @u[\"k\"] = 8'h00; @w[3] = 8'h00;\n"
        "    @d[3][8] = 1'b1; @u[\"k\"][1] = 1'b1; @w[3][2] = 4'b1000;\n"
        "    show();\n"
        "    @d[3][1] = 1'b1; @u[\"k\"][8] = 1'b1; @w[3][1][1] = 1'b1;\n"
        "    show();\n"
        "    @d[3][7:6] = 2'b11; @u[\"k\"][2+:2] = 2'b11;\n"
        "    @w[3][2][3:2] = 2'b11;\n"
        "    show();\n"
        "    @d[3][o] = 1'b1; @d[3][n] = 1'b1; @u[\"k\"][o] = 1'b1;\n"
        "    @u[\"k\"][n] = 1'b1; @w[3][o] = 4'hf; @w[3][n] = 4'hf;\n"
        "    show();\n"
        "    @d[3][5] <= 1'b1; @u[\"k\"][4] <= 1'b1; @w[3][2] <= 4'hf;\n"
        "    #1 show();\n"
        "    $display(\"%b%b%b\", @d[3][8], @u[\"k\"][8], @w[3][1][4]);\n"
        "  end\n"
        "endmodule\n",
        "@", owner);
    EXPECT_EQ(RunCapture(kSrc, f), "808080 818181 e1e1e1 e1e1e1 f1f1f1 110\n")
        << kSrc;
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
  }
}

TEST(SelectAddressSim, AParameterReadsTheDeclaredBitsOfAnAssociativeParameter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C #(parameter logic [8:1] P [int] = '{3: 8'h92},\n"
          "          parameter logic [1:8] U [string] = '{\"k\": 8'h92},\n"
          "          parameter logic [2:1][4:1] W [int] = '{3: 8'h92});\n"
          "  localparam logic [1:0] PB = {P[3][8], P[3][1]};\n"
          "  localparam logic [1:0] UB = {U[\"k\"][1], U[\"k\"][8]};\n"
          "  localparam logic [3:0] PP = P[3][8:5];\n"
          "  localparam logic [3:0] UP = U[\"k\"][1:4];\n"
          "  localparam logic [3:0] WP = W[3][2];\n"
          "endclass\n"
          "module t;\n"
          "  initial $display(\"%b %b %h %h %h\", C#()::PB, C#()::UB,\n"
          "                   C#()::PP, C#()::UP, C#()::WP);\n"
          "endmodule\n",
          f),
      "10 10 9 9 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectAddressSim, AnInitializerReachesTheDeclaredBitsOfALaterArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  int walked = fill();\n"
                       "  logic [8:1] m [int];\n"
                       "  function automatic int fill();\n"
                       "    int n = 0;\n"
                       "    m[3][8] = 1'b1;\n"
                       "    foreach (m[k, b]) n = n * 10 + b;\n"
                       "    return n;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module t;\n"
                       "  initial $display(\"%0d %b\", pk::walked, pk::m[3]);\n"
                       "endmodule\n",
                       f),
            "87654321 1xxxxxxx\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct SelectForms {
  const char* type;
  const char* left;
  const char* right;
  const char* written;
  const char* bit;
};

std::string SelectCheck(const SelectForms& forms, const std::string& element) {
  std::string check =
      "    {E} = 8'h92;\n"
      "    $write(\"%h%h%h%h \", {E}{L}, {E}{R}, {E}[o], {E}[n]);\n"
      "    {E}[o] = 1'b1; {E}[n] = 1'b1;\n"
      "    {E}{W} = 4'h6; {E}{B} = 1'b1;\n"
      "    $write(\"%h \", {E});\n";
  check = EveryMarkReplaced(std::move(check), "{E}", element);
  check = EveryMarkReplaced(std::move(check), "{L}", forms.left);
  check = EveryMarkReplaced(std::move(check), "{R}", forms.right);
  check = EveryMarkReplaced(std::move(check), "{W}", forms.written);
  return EveryMarkReplaced(std::move(check), "{B}", forms.bit);
}

std::string NestedSelectChecks(const SelectForms& forms,
                               std::string_view owner) {
  std::string checks;
  for (const char* element :
       {"qq[0][0]", "dd[0][1]", "qd[0][1]", "dq[0][0]", "aa[1][2]", "qf[0][1]",
        "df[0][1][0]", "aq[3][0]", "af[3][1]", "fq[1][0]"})
    checks += SelectCheck(forms, std::format("{}{}", owner, element));
  return checks;
}

std::string NestedSelectSource(const SelectForms& forms) {
  const std::string kArrays =
      "  {T} qq [$][$], dd [][], qd [$][], dq [][$];\n"
      "  {T} aa [int][int];\n"
      "  {T} qf [$][2];\n"
      "  {T} df [][2][2];\n"
      "  {T} aq [int][$];\n"
      "  {T} af [int][2];\n"
      "  {T} fq [2][$];\n";
  const std::string kFilled =
      "    {O}qq.push_back('{8'h00}); {O}qd.push_back('{8'h00, 8'h00});\n"
      "    {O}dd = new[1]; {O}dd[0] = new[2];\n"
      "    {O}dq = new[1]; {O}dq[0].push_back(8'h00);\n"
      "    {O}qf.push_back('{8'h00, 8'h00}); {O}df = new[1];\n"
      "    {O}aq[3].push_back(8'h00); {O}fq[1].push_back(8'h00);\n";
  return EveryMarkReplaced(
      "class C;\n" + kArrays + "  function void own(int o, int n);\n" +
          NestedSelectChecks(forms, "") +
          "  endfunction\n"
          "endclass\n"
          "module t;\n" +
          kArrays +
          "  C h = new;\n"
          "  int o = 0, n = 9;\n"
          "  function automatic void passed({T} a [$][$], int o, int n);\n" +
          SelectCheck(forms, "a[0][0]") +
          "  endfunction\n"
          "  initial begin\n" +
          EveryMarkReplaced(kFilled, "{O}", "") +
          EveryMarkReplaced(kFilled, "{O}", "h.") +
          NestedSelectChecks(forms, "") + NestedSelectChecks(forms, "h.") +
          "    h.own(o, n);\n"
          "    passed(qq, o, n);\n"
          "    $display(\"%h\", qq[0][0]);\n"
          "  end\n"
          "endmodule\n",
      "{T}", forms.type);
}

TEST(SelectAddressSim, EveryNestedElementIsSelectedAsItsTypeDeclaresIt) {
  std::string expected;
  for (int k = 0; k < 31; ++k) expected += "92xx 63 ";
  expected += "63\n";
  for (const SelectForms& forms : {SelectForms{.type = "logic [8:1]",
                                               .left = "[8:5]",
                                               .right = "[4-:4]",
                                               .written = "[5+:4]",
                                               .bit = "[1]"},
                                   SelectForms{.type = "logic [1:8]",
                                               .left = "[1:4]",
                                               .right = "[5+:4]",
                                               .written = "[4-:4]",
                                               .bit = "[8]"},
                                   SelectForms{.type = "logic [2:1][4:1]",
                                               .left = "[2]",
                                               .right = "[1]",
                                               .written = "[2]",
                                               .bit = "[1][1]"}}) {
    SimFixture f;
    const std::string kSource = NestedSelectSource(forms);
    EXPECT_EQ(RunCapture(kSource, f), expected) << kSource;
    EXPECT_FALSE(f.diag.HasErrors()) << kSource;
  }
}

}  // namespace
