#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(StreamExpressionConcat, StreamingMultipleElements) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] result;\n"
      "  initial result = {>> {4'hA, 4'h5}};\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xA5u);
}

TEST(StreamExpressionConcat, ThreeElementsLeftToRight) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [23:0] dst;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'h11;\n"
      "    b = 8'h22;\n"
      "    c = 8'h33;\n"
      "    dst = {>> {a, b, c}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x112233u);
}

TEST(StreamExpressionConcat, UnequalWidthElementsLeftToRight) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [11:0] dst;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] b;\n"
      "  initial begin\n"
      "    a = 8'hAB;\n"
      "    b = 4'hC;\n"
      "    dst = {>> {a, b}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABCu);
}

TEST(StreamExpressionConcat, PackSingleElementPreservesValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    a = 8'h5A;\n"
      "    b = {>> {a}};\n"
      "  end\n"
      "endmodule\n",
      f, "b");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x5Au);
}

TEST(StreamExpressionConcat, NestedStreamingConcatAsElement) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  logic [15:0] dst;\n"
      "  initial begin\n"
      "    a = 8'hAB;\n"
      "    b = 8'hCD;\n"
      "    dst = {>> {{>> {a}}, b}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABCDu);
}

TEST(StreamExpressionConcat, NestedStreamingConcatBitStreamCast) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] x, dst;\n"
      "  initial begin\n"
      "    x = 16'hABCD;\n"
      "    dst = {>> {{<< 8 {x}}}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xCDABu);
}

TEST(StreamExpressionConcat, UnpackedArrayStreamedInForeachOrder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] arr [0:2];\n"
      "  logic [23:0] dst;\n"
      "  initial begin\n"
      "    arr[0] = 8'h11;\n"
      "    arr[1] = 8'h22;\n"
      "    arr[2] = 8'h33;\n"
      "    dst = {>> {arr}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x112233u);
}

TEST(StreamExpressionConcat, UnpackedArrayNonZeroLowBound) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] e [3:4];\n"
      "  logic [15:0] dst;\n"
      "  initial begin\n"
      "    e[3] = 8'hAA;\n"
      "    e[4] = 8'hBB;\n"
      "    dst = {>> {e}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAABBu);
}

TEST(StreamExpressionConcat, UnpackedArrayUnwrittenElementKeepsX) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] arr [0:2];\n"
      "  logic [23:0] dst;\n"
      "  initial begin\n"
      "    arr[0] = 8'h11;\n"
      "    arr[2] = 8'h33;\n"
      "    dst = {>> {arr}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(var->value.IsKnown());
  EXPECT_EQ((var->value.words[0].aval >> 16U) & 0xFFu, 0x11u);
  EXPECT_EQ(var->value.words[0].aval & 0xFFu, 0x33u);
  EXPECT_EQ((var->value.words[0].bval >> 8U) & 0xFFu, 0xFFu);
}

TEST(StreamExpressionConcat, ArrayThenScalarAppendsToRight) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] m [0:1];\n"
      "  logic [7:0] tail;\n"
      "  logic [23:0] dst;\n"
      "  initial begin\n"
      "    m[0] = 8'hAA;\n"
      "    m[1] = 8'hBB;\n"
      "    tail = 8'hCC;\n"
      "    dst = {>> {m, tail}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAABBCCu);
}

TEST(StreamExpressionConcat, MultiDimUnpackedArrayStreamedRowMajor) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] arr [0:1][0:2];\n"
      "  logic [47:0] dst;\n"
      "  initial begin\n"
      "    arr[0][0] = 8'h11;\n"
      "    arr[0][1] = 8'h22;\n"
      "    arr[0][2] = 8'h33;\n"
      "    arr[1][0] = 8'h44;\n"
      "    arr[1][1] = 8'h55;\n"
      "    arr[1][2] = 8'h66;\n"
      "    dst = {>> {arr}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x112233445566ull);
}

TEST(StreamExpressionConcat, QueueStreamedInForeachOrder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  byte q [$] = '{8'h11, 8'h22, 8'h33};\n"
      "  logic [23:0] dst;\n"
      "  initial dst = {>> {q}};\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x112233u);
}

TEST(StreamExpressionConcat, DynamicArrayStreamedInForeachOrder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] d [] = '{8'h11, 8'h22, 8'h33};\n"
      "  logic [23:0] dst;\n"
      "  initial dst = {>> {d}};\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x112233u);
}

TEST(StreamExpressionConcat, AssocArrayStreamedInIndexSortedOrder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  byte aa [int];\n"
      "  logic [23:0] dst;\n"
      "  initial begin\n"
      "    aa[2] = 8'h33;\n"
      "    aa[0] = 8'h11;\n"
      "    aa[1] = 8'h22;\n"
      "    dst = {>> {aa}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x112233u);
}

TEST(StreamExpressionConcat, AssocArrayStringKeyStreamedInKeySortedOrder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  byte aa [string];\n"
      "  logic [23:0] dst;\n"
      "  initial begin\n"
      "    aa[\"c\"] = 8'h33;\n"
      "    aa[\"a\"] = 8'h11;\n"
      "    aa[\"b\"] = 8'h22;\n"
      "    dst = {>> {aa}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x112233u);
}

TEST(StreamExpressionConcat, StructMembersStreamedInDeclarationOrder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  struct packed { logic [7:0] a; logic [7:0] b; } st;\n"
      "  logic [15:0] dst;\n"
      "  initial begin\n"
      "    st.a = 8'hAB;\n"
      "    st.b = 8'hCD;\n"
      "    dst = {>> {st}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABCDu);
}

TEST(StreamExpressionConcat, UntaggedUnionStreamsFirstMemberOnly) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  union packed { logic [7:0] a; logic [7:0] b; } u;\n"
      "  logic [15:0] dst;\n"
      "  initial begin\n"
      "    u.a = 8'hAB;\n"
      "    dst = {>> {u}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAB00u);
}

TEST(StreamExpressionConcat, NullClassHandleSkipped) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "class C;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  C h;\n"
      "  logic [7:0] tail;\n"
      "  logic [15:0] dst;\n"
      "  initial begin\n"
      "    tail = 8'hCD;\n"
      "    dst = {>> {h, tail}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xCD00u);
}

TEST(StreamExpressionConcat, NonNullClassHandleStreamsBaseFirstInDeclOrder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "class Base;\n"
      "  byte b0;\n"
      "  byte b1;\n"
      "endclass\n"
      "class Derived extends Base;\n"
      "  byte d;\n"
      "endclass\n"
      "module t;\n"
      "  Derived obj;\n"
      "  logic [23:0] dst;\n"
      "  initial begin\n"
      "    obj = new;\n"
      "    obj.b0 = 8'h11;\n"
      "    obj.b1 = 8'h22;\n"
      "    obj.d = 8'h33;\n"
      "    dst = {>> {obj}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x112233u);
}

TEST(StreamExpressionConcat, ChildInstanceUnionStreamsFirstMemberOnly) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module M;\n"
      "  union { bit [7:0] a; bit [15:0] b; } u;\n"
      "  logic [15:0] dst;\n"
      "  initial begin\n"
      "    u.a = 8'hAB;\n"
      "    dst = {>> {u}};\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  M m();\n"
      "endmodule\n",
      f, "m.dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xAB00u);
}

TEST(StreamExpressionConcat, WideStructMemberStreamsEveryWord) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  struct packed { logic [95:0] big; logic [7:0] low8; } s;\n"
      "  logic [103:0] dst;\n"
      "  initial begin\n"
      "    s.big = 96'h0123_4567_89AB_CDEF_0F1E_2D3C;\n"
      "    s.low8 = 8'hA5;\n"
      "    dst = {>> {s}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  ASSERT_EQ(var->value.width, 104u);
  ASSERT_EQ(var->value.nwords, 2u);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.words[0].aval, 0xABCDEF0F1E2D3CA5u);
  EXPECT_EQ(var->value.words[1].aval, 0x0123456789u);
}

TEST(StreamExpressionConcat, WideUnionFirstMemberStreamsEveryWord) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  union packed { logic [95:0] w; logic [95:0] v; } u;\n"
      "  logic [95:0] dst;\n"
      "  initial begin\n"
      "    u.w = 96'hFEDC_BA98_7654_3210_0F0F_A5A5;\n"
      "    dst = {>> {u}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  ASSERT_EQ(var->value.width, 96u);
  ASSERT_EQ(var->value.nwords, 2u);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.words[0].aval, 0x765432100F0FA5A5u);
  EXPECT_EQ(var->value.words[1].aval, 0xFEDCBA98u);
}

TEST(StreamExpressionConcat, StructMemberXBitsStreamAsX) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  struct packed { logic [7:0] hi; logic [7:0] lo; } s;\n"
      "  logic [15:0] dst;\n"
      "  initial begin\n"
      "    s.hi = 8'b1010_xxxx;\n"
      "    s.lo = 8'h5A;\n"
      "    dst = {>> {s}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(var->value.IsKnown());
  EXPECT_EQ(var->value.words[0].bval & 0xFFFFu, 0x0F00u);
  EXPECT_EQ((var->value.words[0].aval >> 12U) & 0xFu, 0xAu);
  EXPECT_EQ(var->value.words[0].aval & 0xFFu, 0x5Au);
}

TEST(StreamingConcatSim, AnUnpackedArrayStreamsLeftToRight) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [10:0] up [3:0]; logic [43:0] w;\n"
      "  logic [10:0] p1, p2, p3, p4;\n"
      "  initial begin\n"
      "    up[3] = 11'h123; up[2] = 11'h456; up[1] = 11'h789; up[0] = "
      "11'h0AB;\n"
      "    w = {>>{up}}; {>>{p1, p2, p3, p4}} = up;\n"
      "    $display(\"%h %h %h %h %h\", w, p1, p2, p3, p4);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "24715bc48ab 123 456 789 0ab\n");
}

TEST(StreamingConcatSim, AByteQueueFromAConcatenationStreamsItsBytes) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  byte qb[$] = {1, 2, 3}; byte qp[$];\n"
      "  byte q12[$] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12};\n"
      "  logic [23:0] w1, w2; int lh, ll, lc;\n"
      "  initial begin\n"
      "    qp = {1, 2, 3};\n"
      "    w1 = {>>{qb}}; w2 = {>>{qp}};\n"
      "    {<< byte{lh, ll, lc}} = q12;\n"
      "    $display(\"%h %h %h %h %h\", w1, w2, lh, ll, lc);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "010203 010203 0c0b0a09 08070605 04030201\n");
}

TEST(StreamingConcatSim, ClassMembersAndPackedUnionsStreamAsTheClauseSays) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class Q; byte v; endclass\n"
                 "  class B; byte b0; endclass\n"
                 "  class P extends B;\n"
                 "    int a; byte q[$]; byte d[]; byte f[2]; Q h, n;\n"
                 "  endclass\n"
                 "  P p;\n"
                 "  union soft { bit [3:0] a; bit [7:0] b; } u;\n"
                 "  bit [87:0] r;\n"
                 "  bit [7:0] ur;\n"
                 "  initial begin\n"
                 "    p = new; p.b0 = 8'h0B; p.a = 1;\n"
                 "    p.q = '{8'h11, 8'h22}; p.d = new[1]; p.d[0] = 8'h33;\n"
                 "    p.f[0] = 8'h44; p.f[1] = 8'h55;\n"
                 "    p.h = new; p.h.v = 8'h66;\n"
                 "    r = {>> {p}};\n"
                 "    u.b = 8'hA5;\n"
                 "    ur = {>> {u}};\n"
                 "    $display(\"%h %h\", r, ur);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0b00000001112233445566 a5\n");
}

TEST(StreamingConcatSim, ThisStreamsTheMembersOfTheObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B; bit [3:0] b = 4'h1; endclass\n"
          "class X extends B;\n"
          "  bit [3:0] x = 4'h2;\n"
          "  function bit [7:0] ret(); return {>>{this}}; endfunction\n"
          "  function bit [7:0] asg();\n"
          "    bit [7:0] r; r = {>>{this}}; return r;\n"
          "  endfunction\n"
          "  function bit [7:0] cst(); return 8'({<<4{this}}); endfunction\n"
          "endclass\n"
          "class P;\n"
          "  protected bit [3:0] p = 4'h5; local bit [3:0] l = 4'h6;\n"
          "  function bit [7:0] me(); return {>>{this}}; endfunction\n"
          "endclass\n"
          "module m;\n"
          "  X xo; P po;\n"
          "  initial begin\n"
          "    xo = new; po = new;\n"
          "    $display(\"%h %h %h %h\", xo.ret(), xo.asg(), xo.cst(), "
          "po.me());\n"
          "  end\n"
          "endmodule\n",
          f),
      "12 12 21 56\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, ANamedHandleInAMethodStreamsTheMembersOfTheObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B; bit [3:0] b = 4'h1; endclass\n"
          "class X extends B;\n"
          "  bit [3:0] x = 4'h2;\n"
          "  function bit [7:0] me(); X o = this; return {>>{o}}; endfunction\n"
          "  function bit [7:0] other(X y); return {>>{y}}; endfunction\n"
          "endclass\n"
          "class P;\n"
          "  protected bit [3:0] p = 4'h5; local bit [3:0] l = 4'h6;\n"
          "  function bit [7:0] me(P o); bit [7:0] r; r = {>>{o}}; return r; "
          "endfunction\n"
          "endclass\n"
          "module m;\n"
          "  X xo, x2; P po;\n"
          "  initial begin\n"
          "    xo = new; x2 = new; x2.x = 4'h7; po = new;\n"
          "    $display(\"%h %h %h\", xo.me(), xo.other(x2), po.me(po));\n"
          "  end\n"
          "endmodule\n",
          f),
      "12 17 56\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, ABaseClassesHiddenMemberIsStreamedBesideItsHider) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class Q; byte v; endclass\n"
                 "  class P;\n"
                 "    byte x = 8'h11; Q h = new; byte q[$];\n"
                 "    function void fill();\n"
                 "      h.v = 8'h22; q.push_back(8'h33);\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  class D extends P;\n"
                 "    byte x = 8'h44; Q h = new; byte q[2] = '{8'h55, 8'h66};\n"
                 "    function void own(); h.v = 8'h77; endfunction\n"
                 "  endclass\n"
                 "  D d = new;\n"
                 "  P p = d;\n"
                 "  bit [55:0] r, s;\n"
                 "  initial begin\n"
                 "    d.fill(); d.own();\n"
                 "    r = {>>{d}}; s = {>>{p}};\n"
                 "    $display(\"%h %h\", r, s);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11223344775566 11223344775566\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AClassesParametersAreNoDataMembers) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class B #(int W = 8); byte b = 8'h11; endclass\n"
                 "  class C #(int N = 4, type T = byte, int A[2] = '{1, 2})\n"
                 "      extends B #(N);\n"
                 "    parameter int P = 7;\n"
                 "    localparam int L = 9;\n"
                 "    T c = 8'h22;\n"
                 "  endclass\n"
                 "  C #() c = new;\n"
                 "  C #(5, shortint) s = new;\n"
                 "  bit [15:0] r;\n"
                 "  bit [23:0] u;\n"
                 "  initial begin\n"
                 "    r = {>>{c}}; u = {>>{s}};\n"
                 "    $display(\"%h %h\", r, u);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1122 110022\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AHandleReachedInAnyWayStreamsItsObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class Q;\n"
          "    byte v;\n"
          "    function new(byte x); v = x; endfunction\n"
          "  endclass\n"
          "  class O; Q h; Q a[2]; endclass\n"
          "  typedef struct { byte n; Q h; } S;\n"
          "  O o = new;\n"
          "  Q a[2], q[$], m[string], six;\n"
          "  S s;\n"
          "  bit [7:0] r[8];\n"
          "  function automatic Q made(); Q n = new(8'h55); return n; "
          "endfunction\n"
          "  initial begin\n"
          "    o.h = new(8'h11); a[1] = new(8'h22); six = new(8'h66);\n"
          "    q.push_back(a[1]); m[\"k\"] = six; s.h = six; o.a[1] = o.h;\n"
          "    r[0] = {>>{o.h}}; r[1] = {>>{a[1]}}; r[2] = {>>{q[0]}};\n"
          "    r[3] = {>>{m[\"k\"]}}; r[4] = {>>{made()}}; r[5] = {>>{s.h}};\n"
          "    r[6] = {>>{o.a[1]}}; r[7] = {>>{a[0], six}};\n"
          "    $display(\"%h %h %h %h %h %h %h %h\", r[0], r[1], r[2], r[3],\n"
          "             r[4], r[5], r[6], r[7]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "11 22 22 66 55 66 11 66\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AnArrayOfHandlesStreamsEachObjectAndSkipsANullOne) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  class Q;\n"
                "    byte v;\n"
                "    function new(byte x); v = x; endfunction\n"
                "  endclass\n"
                "  class O; Q a[2]; Q q[$]; Q d[]; Q m[int]; endclass\n"
                "  Q a[3], q[$], d[], m[int];\n"
                "  O o = new;\n"
                "  bit [55:0] r;\n"
                "  bit [39:0] s;\n"
                "  initial begin\n"
                "    a[0] = new(1); a[2] = new(3);\n"
                "    q.push_back(a[0]); q.push_back(a[1]); q.push_back(a[2]);\n"
                "    d = new[2]; d[1] = a[2];\n"
                "    m[5] = a[2]; m[4] = a[1]; m[3] = a[0];\n"
                "    r = {>>{a, q, d, m}};\n"
                "    o.a[1] = a[0];\n"
                "    o.q.push_back(a[2]); o.q.push_back(a[1]);\n"
                "    o.d = new[1]; o.d[0] = a[0];\n"
                "    o.m[2] = a[2]; o.m[1] = a[0];\n"
                "    s = {>>{o}};\n"
                "    $display(\"%h %h\", r, s);\n"
                "  end\n"
                "endmodule\n",
                f),
            "01030103030103 0103010103\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AnObjectsArraysOfEveryKindStreamTheirElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    byte s[int]; byte t[string];\n"
                 "    byte m[2][2] = '{'{8'h11, 8'h22}, '{8'h33, 8'h44}};\n"
                 "    byte c[2][1][2];\n"
                 "    byte e[2][$];\n"
                 "  endclass\n"
                 "  C c = new;\n"
                 "  bit [119:0] r;\n"
                 "  initial begin\n"
                 "    c.s[7] = 8'h02; c.s[3] = 8'h01;\n"
                 "    c.t[\"b\"] = 8'h04; c.t[\"a\"] = 8'h03;\n"
                 "    c.c[0][0][0] = 8'h05; c.c[0][0][1] = 8'h06;\n"
                 "    c.c[1][0][0] = 8'h07; c.c[1][0][1] = 8'h08;\n"
                 "    c.e[0].push_back(8'h09);\n"
                 "    c.e[1].push_back(8'h0a); c.e[1].push_back(8'h0b);\n"
                 "    r = {>>{c}};\n"
                 "    $display(\"%h\", r);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "010203041122334405060708090a0b\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AnElementThatIsAnArrayStreamsItsOwnElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C; byte q[$][2]; byte d[][2]; endclass\n"
                 "  byte q[$][2], d[][2], m[int][2], p[2];\n"
                 "  C c = new;\n"
                 "  bit [63:0] r;\n"
                 "  bit [31:0] s;\n"
                 "  initial begin\n"
                 "    p = '{8'h11, 8'h22}; q.push_back(p); c.q.push_back(p);\n"
                 "    d = new[1]; d[0] = '{8'h33, 8'h44};\n"
                 "    c.d = new[1]; c.d[0] = d[0];\n"
                 "    m[4] = '{8'h77, 8'h88}; m[1] = '{8'h55, 8'h66};\n"
                 "    r = {>>{q, d, m}}; s = {>>{c}};\n"
                 "    $display(\"%h %h\", r, s);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1122334455667788 11223344\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AnUnpackedUnionMemberStreamsItsFirstMemberOnly) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef union { bit [7:0] a; bit [15:0] b; } U;\n"
                       "  typedef struct { byte n; U u; byte c; } S;\n"
                       "  class C; U u; S s; byte z; endclass\n"
                       "  C c = new;\n"
                       "  S s;\n"
                       "  bit [39:0] r;\n"
                       "  bit [23:0] v;\n"
                       "  initial begin\n"
                       "    s.n = 8'h22; s.u.a = 8'h33; s.c = 8'h44;\n"
                       "    c.u.a = 8'h11; c.s = s; c.z = 8'h55;\n"
                       "    r = {>>{c}}; v = {>>{s}};\n"
                       "    $display(\"%h %h\", r, v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1122334455 223344\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, ADescendingDimensionStreamsFromItsLeftBound) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C; byte f[1:0]; byte m[1:0][0:1]; endclass\n"
                 "  C c = new;\n"
                 "  byte a[1:0][2], b[2][1:0], e[1:0][1:0];\n"
                 "  bit [47:0] r;\n"
                 "  bit [31:0] u, v, w;\n"
                 "  initial begin\n"
                 "    c.f[1] = 8'h11; c.f[0] = 8'h22;\n"
                 "    c.m[1][0] = 8'h33; c.m[1][1] = 8'h44;\n"
                 "    c.m[0][0] = 8'h55; c.m[0][1] = 8'h66;\n"
                 "    a[1][0] = 1; a[1][1] = 2; a[0][0] = 3; a[0][1] = 4;\n"
                 "    b[0][1] = 1; b[0][0] = 2; b[1][1] = 3; b[1][0] = 4;\n"
                 "    e[1][1] = 1; e[1][0] = 2; e[0][1] = 3; e[0][0] = 4;\n"
                 "    r = {>>{c}}; u = {>>{a}}; v = {>>{b}}; w = {>>{e}};\n"
                 "    $display(\"%h %h %h %h\", r, u, v, w);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "112233445566 01020304 01020304 01020304\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AStructuresVariableSizeMembersStreamTheirElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { byte n; byte d[$]; byte c; } S;\n"
                 "  typedef struct { byte d[]; byte m[int]; string t; } A;\n"
                 "  typedef struct { S s; byte z; } N;\n"
                 "  class C; S s; endclass\n"
                 "  S s, a[2];\n"
                 "  A b;\n"
                 "  N n;\n"
                 "  C c = new;\n"
                 "  bit [31:0] r, y;\n"
                 "  bit [47:0] v;\n"
                 "  bit [39:0] w, x;\n"
                 "  initial begin\n"
                 "    s.n = 8'h11; s.d = '{8'h22, 8'h33}; s.c = 8'h44;\n"
                 "    a[0] = s; a[1].n = 8'h55; a[1].c = 8'h66;\n"
                 "    b.d = '{8'h77}; b.m[2] = 8'h99; b.m[1] = 8'h88;\n"
                 "    b.t = \"hi\";\n"
                 "    n.s = s; n.z = 8'haa;\n"
                 "    c.s = s;\n"
                 "    r = {>>{s}}; v = {>>{a}}; w = {>>{b}}; x = {>>{n}};\n"
                 "    y = {>>{c}};\n"
                 "    $display(\"%h %h %h %h %h\", r, v, w, x, y);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11223344 112233445566 7788996869 11223344aa 11223344\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AnObjectReachingItselfIsReportedAndTheRunGoesOn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class N; byte v = 8'h11; N next; endclass\n"
                       "  class T; N l, r; endclass\n"
                       "  N a = new, b = new, c = new, d = new;\n"
                       "  T two = new;\n"
                       "  bit [15:0] r;\n"
                       "  initial begin\n"
                       "    a.next = b; b.next = a; c.next = c;\n"
                       "    two.l = d; two.r = d;\n"
                       "    r = {>>{two}};\n"
                       "    $display(\"%h\", r);\n"
                       "    r = {>>{a}};\n"
                       "    r = {>>{c}};\n"
                       "    $display(\"done\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1111\ndone\n");
  for (const int kLine : {12, 13}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "the streamed object holds a handle to itself",
                              kLine, "11.4.14.1"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(StreamingConcatSim, AMemberOfNoBitStreamTypeIsSkippedAndReported) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("interface I; logic s; endinterface\n"
                 "module t;\n"
                 "  class R; byte a = 8'h11; real r = 1.5; byte b = 8'h22;\n"
                 "  endclass\n"
                 "  class E; byte a = 8'h33; event e; byte b = 8'h44;\n"
                 "  endclass\n"
                 "  class H; byte a = 8'h55; chandle h; byte b = 8'h66;\n"
                 "  endclass\n"
                 "  class V; byte a = 8'h77; virtual I i; byte b = 8'h88;\n"
                 "  endclass\n"
                 "  typedef struct { byte a; shortreal r; byte b; } S;\n"
                 "  R r = new; E e = new; H h = new; V v = new; S s;\n"
                 "  bit [15:0] w[6];\n"
                 "  initial begin\n"
                 "    s.a = 8'h99; s.r = 2.5; s.b = 8'haa;\n"
                 "    w[0] = {>>{r}};\n"
                 "    w[1] = {>>{e}};\n"
                 "    w[2] = {>>{h}};\n"
                 "    w[3] = {>>{v}};\n"
                 "    w[4] = {>>{s}};\n"
                 "    w[5] = {>>{r.a, r.r, r.b}};\n"
                 "    $display(\"%h %h %h %h %h %h\", w[0], w[1], w[2], w[3],\n"
                 "             w[4], w[5]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1122 3344 5566 7788 99aa 1122\n");
  for (const int kLine : {16, 17, 18, 19, 20, 21}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "a value of no bit-stream type is not streamed",
                              kLine, "11.4.14.1"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 6u);
}

}  // namespace
