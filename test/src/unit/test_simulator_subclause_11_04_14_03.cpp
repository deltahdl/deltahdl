#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_stream_unpack_ab.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/sim_context.h"

using namespace delta;

namespace {

TEST(StreamingUnpackSim, RightShiftUnpacksMostSignificantFirst) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c, d;\n"
      "  initial {>> {a, b, c, d}} = 32'hDEADBEEF;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0xDEu);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0xADu);
  EXPECT_EQ(f.ctx.FindVariable("c")->value.ToUint64(), 0xBEu);
  EXPECT_EQ(f.ctx.FindVariable("d")->value.ToUint64(), 0xEFu);
}

TEST(StreamingUnpackSim, SourceWiderConsumesFromMostSignificantEnd) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial {>> {a, b}} = 32'hABCD1234;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0xABu);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0xCDu);
}

TEST(StreamingUnpackSim, SourceNarrowerThanTargetsErrors) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c, d;\n"
      "  initial {>> {a, b, c, d}} = 16'hABCD;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "too few bits in stream for streaming unpack", 3,
                            "11.4.14.3"));
}

TEST(StreamingUnpackSim, SourceIsAnotherStreamingConcat) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c, d;\n"
      "  initial begin\n"
      "    c = 8'h12;\n"
      "    d = 8'h34;\n"
      "    {>> {a, b}} = {>> {c, d}};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0x12u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0x34u);
}

TEST(StreamingUnpackSim, LeftShiftByteSliceUnpackReversesBytes) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial {<< byte {a, b}} = 16'hABCD;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0xCDu);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0xABu);
}

TEST(StreamingUnpackSim, FourStateStreamCastsIntoTwoStateTarget) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit [7:0] a, b;\n"
      "  logic [15:0] s;\n"
      "  initial begin\n"
      "    s = 16'hABxx;\n"
      "    {>> {a, b}} = s;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), 0xABu);
  EXPECT_EQ(vb->value.ToUint64(), 0x00u);
  EXPECT_EQ(vb->value.words[0].bval & 0xFFu, 0u);
}

TEST(StreamingUnpackSim, FourStateStreamPreservedInFourStateTarget) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  logic [15:0] s;\n"
      "  initial begin\n"
      "    s = 16'hABxx;\n"
      "    {>> {a, b}} = s;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), 0xABu);
  EXPECT_EQ(va->value.words[0].bval & 0xFFu, 0u);
  EXPECT_EQ(vb->value.words[0].bval & 0xFFu, 0xFFu);
}

TEST(StreamingUnpackSim, TwoStateStreamCastsIntoFourStateTarget) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  bit [15:0] s;\n"
      "  initial begin\n"
      "    s = 16'hABCD;\n"
      "    {>> {a, b}} = s;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), 0xABu);
  EXPECT_EQ(vb->value.ToUint64(), 0xCDu);
  EXPECT_EQ(va->value.words[0].bval & 0xFFu, 0u);
  EXPECT_EQ(vb->value.words[0].bval & 0xFFu, 0u);
}

TEST(StreamingUnpackSim, NullClassHandleTargetIsSkipped) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  C h;\n"
      "  logic [7:0] a, b;\n"
      "  initial {>> {h, a, b}} = 16'hABCD;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0xABu);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0xCDu);
  EXPECT_EQ(f.ctx.FindVariable("h")->value.ToUint64(), 0u);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, SelectElementTakesOnlyTheBitsItNames) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    a = 8'hF0;\n"
      "    b = 8'h0F;\n"
      "    {>> {a[3:0], b}} = 16'h9ABC;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0xF9u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0xABu);
}

TEST(StreamingUnpackSim, SelectElementSizesTheStreamByItsOwnWidth) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    a = 8'hF0;\n"
      "    b = 8'h0F;\n"
      "    {>> {a[3:0], b}} = 12'h9AB;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_FALSE(f.diag.HasErrors());
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), 0xF9u);
  EXPECT_EQ(vb->value.ToUint64(), 0xABu);
}

TEST(StreamingUnpackSim,
     OutOfBoundsBitSelectElementStillClaimsItsBitOfTheStream) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    {>> {c, a[9], b}} = 17'h1AAC3;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0x1Au);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0xC3u);
  EXPECT_EQ(f.ctx.FindVariable("c")->value.ToUint64(), 0xD5u);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim,
     WhollyOutOfBoundsPartSelectElementClaimsTheWidthItsIndicesName) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    {>> {c, a[11:9], b}} = 19'h6ABC3;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("c")->value.ToUint64(), 0xD5u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0xC3u);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0x1Au);
}

TEST(StreamingUnpackSim,
     PartiallyOutOfBoundsPartSelectElementWritesOnlyItsInRangeBits) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    {>> {c, a[9:6], b}} = 20'hD5AC3;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  auto* vc = f.ctx.FindVariable("c");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  ASSERT_NE(vc, nullptr);
  EXPECT_EQ(vc->value.ToUint64(), 0xD5u);
  EXPECT_EQ(vb->value.ToUint64(), 0xC3u);
  EXPECT_EQ(va->value.ToUint64(), 0x9Au);
}

TEST(StreamingUnpackSim, NonblockingStreamingUnpackIntegration) {
  SimFixture f;
  RunStreamUnpackAbcdIntoAB(f,
                            "module t;\n"
                            "  logic [7:0] a, b;\n"
                            "  initial {>> {a, b}} <= 16'hABCD;\n"
                            "endmodule\n");
}

TEST(StreamingUnpackSim, NonblockingSelectElementTakesOnlyTheBitsItNames) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    a = 8'hF0;\n"
      "    b = 8'h0F;\n"
      "    {>> {a[3:0], b}} <= 16'h9ABC;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), 0xF9u);
  EXPECT_EQ(vb->value.ToUint64(), 0xABu);
}

TEST(StreamingUnpackSim,
     NonblockingOutOfBoundsBitSelectElementStillClaimsItsBit) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    {>> {c, a[9], b}} <= 17'h1AAC3;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0xC3u);
  EXPECT_EQ(f.ctx.FindVariable("c")->value.ToUint64(), 0xD5u);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0x1Au);
}

TEST(StreamingUnpackSim, ShortStreamErrorNames11_4_14_3) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] w, x, y, z;\n"
      "  initial {>> {w, x, y, z}} = 8'h5A;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "too few bits in stream", 3,
                            "11.4.14.3"));
}

TEST(StreamingUnpackSim, ShortStreamForwardResolveNames11_4_14_3) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int len;\n"
      "  logic [7:0] body[8];\n"
      "  initial {>> {len, body with [0 +: len]}} = {32'd4, 8'hAA};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "too few bits in stream", 4,
                            "11.4.14.3"));
}

TEST(StreamingUnpackSim,
     ShortStreamWithOutOfBoundsSelectElementNames11_4_14_3) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    {>> {c, a[9], b}} = 16'hD5C3;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "too few bits in stream", 7,
                            "11.4.14.3"));
  EXPECT_EQ(f.ctx.FindVariable("c")->value.ToUint64(), 0x3Cu);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 0x2Bu);
}

TEST(StreamingUnpackSim, PropertiesThroughAHandleAreUnpackedInto) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct { byte x; byte y; } pair_t;\n"
      "  class C; bit [7:0] d[]; int q[$]; pair_t s; endclass\n"
      "  C h;\n"
      "  logic [15:0] w;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    {>>{h.d}} = 32'h0A0B0C0D;\n"
      "    $write(\"%0d %0d %0d \", h.d.size(), h.d[0], h.d[3]);\n"
      "    {<< byte{h.d}} = 32'h0A0B0C0D;\n"
      "    $write(\"%0d \", h.d[0]);\n"
      "    {>>{h.q}} = 64'hDEADBEEF_00000007;\n"
      "    $write(\"%0d %h \", h.q.size(), h.q[0]);\n"
      "    {>>{h.s}} = 16'h0506;\n"
      "    w = {>>{h.s}};\n"
      "    $display(\"%0d %0d %h\", h.s.x, h.s.y, w);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4 10 13 13 2 deadbeef 5 6 0506\n");
}

TEST(StreamingUnpackSim, AnElementOfASignedQueueOrDynamicArrayIsSigned) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class H; int q[$]; endclass\n"
      "  int lq[$];\n"
      "  int d[];\n"
      "  bit [31:0] u;\n"
      "  H h;\n"
      "  initial begin\n"
      "    u = 32'hDEADBEEF;\n"
      "    {>>{lq}} = 64'hDEADBEEF_00000007;\n"
      "    lq.push_back(u);\n"
      "    d = new[1];\n"
      "    d[0] = u;\n"
      "    h = new;\n"
      "    {>>{h.q}} = u;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", lq[0], lq[1], lq[2], lq[2] < "
      "0,\n"
      "             d[0], h.q[0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "-559038737 7 -559038737 1 -559038737 -559038737\n");
}

TEST(StreamUnpackSim, HandleAndWholeArrayTargetsTakeTheirMembersAndElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; bit [7:0] a, b; endclass\n"
                       "  C h;\n"
                       "  byte arr [2];\n"
                       "  byte m [2][2];\n"
                       "  initial begin\n"
                       "    h = new;\n"
                       "    {>> {h}} = 16'hABCD;\n"
                       "    {>> {arr}} = 16'h1234;\n"
                       "    {>> {m}} = 32'h01020304;\n"
                       "    $display(\"%h %h %h %h %h %h\", h.a, h.b, arr[0],\n"
                       "             arr[1], m[0][1], m[1][0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "ab cd 12 34 02 03\n");
}

TEST(StreamingUnpackSim,
     AnUnpackWritesDeclaredPropertiesAndLeavesTheirRandomModes) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class K; rand bit [7:0] x; rand bit [7:0] y; endclass\n"
                 "module m;\n"
                 "  K h;\n"
                 "  initial begin\n"
                 "    h = new;\n"
                 "    h.x.rand_mode(0);\n"
                 "    {>>{h}} = 16'h5A3C;\n"
                 "    $display(\"%h %h %0d %0d\", h.x, h.y, h.x.rand_mode(),\n"
                 "             h.y.rand_mode());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5a 3c 0 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, ABaseClassesHiddenMemberTakesItsOwnBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class Q; byte v; endclass\n"
                 "  class P; byte x; Q h = new; byte q[1]; endclass\n"
                 "  class D extends P; byte x; Q h = new; byte q[2]; endclass\n"
                 "  D d = new;\n"
                 "  P p = d;\n"
                 "  initial begin\n"
                 "    {>>{d}} = 56'h11223344556677;\n"
                 "    $display(\"%h %h %h\", p.x, p.h.v, p.q[0]);\n"
                 "    $display(\"%h %h %h %h\", d.x, d.h.v, d.q[0], d.q[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11 22 33\n44 55 66 77\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AClassesParametersTakeNoBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class B #(int W = 8); byte b; endclass\n"
                 "  class C #(int N = 4, type T = byte, int A[2] = '{1, 2})\n"
                 "      extends B #(N);\n"
                 "    localparam int L = 9;\n"
                 "    T c;\n"
                 "  endclass\n"
                 "  C #(5, shortint) s = new;\n"
                 "  byte z;\n"
                 "  initial begin\n"
                 "    {>>{s, z}} = 32'h11223344;\n"
                 "    $display(\"%h %h %h\", s.b, s.c, z);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11 2233 44\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AHandleReachedInAnyWayHasItsObjectFilled) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class Q; byte v; endclass\n"
                 "  class O;\n"
                 "    byte n; Q h = new; Q z;\n"
                 "    function void take(bit [15:0] w); {>>{this}} = w; "
                 "endfunction\n"
                 "  endclass\n"
                 "  O o = new, u = new;\n"
                 "  Q a[3], q[$], one = new;\n"
                 "  byte c;\n"
                 "  initial begin\n"
                 "    a[0] = new; a[2] = new; q.push_back(one);\n"
                 "    o.take(16'h1122);\n"
                 "    {>>{u.h, a, q, c}} = 40'h3344556677;\n"
                 "    $display(\"%h %h %h %h %h %h %h\", o.n, o.h.v, u.h.v,\n"
                 "             a[0].v, a[2].v, one.v, c);\n"
                 "    $display(\"%0d %0d\", a[1] == null, o.z == null);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11 22 33 44 55 66 77\n1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AnArrayTakesItsElementsFromTheLeftBoundOfEachRank) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C;\n"
          "    byte f[2]; byte m[2][2]; byte t[1:0][2]; byte z;\n"
          "  endclass\n"
          "  C c = new;\n"
          "  byte a[1:0][2], b[2][1:0], e[1:0][1:0];\n"
          "  initial begin\n"
          "    {>>{c}} = 88'h0102030405060708090a0b;\n"
          "    $display(\"%h %h %h %h %h %h\", c.f[1], c.m[0][1], c.m[1][0],\n"
          "             c.t[1][1], c.t[0][0], c.z);\n"
          "    {>>{a}} = 32'h01020304; {>>{b}} = 32'h01020304;\n"
          "    {>>{e}} = 32'h01020304;\n"
          "    $display(\"%h%h%h%h\", a[1][0], a[1][1], a[0][0], a[0][1]);\n"
          "    $display(\"%h%h%h%h\", b[0][1], b[0][0], b[1][1], b[1][0]);\n"
          "    $display(\"%h%h%h%h\", e[1][1], e[1][0], e[0][1], e[0][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "02 04 05 08 09 0b\n01020304\n01020304\n01020304\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AStructuresQueueTakesWhatItsOtherMembersLeave) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { byte n; byte d[$]; byte c; } S;\n"
                 "  typedef struct { byte d[]; byte c; } D;\n"
                 "  class C; S s; endclass\n"
                 "  S u, w[2], r;\n"
                 "  D v;\n"
                 "  C c = new;\n"
                 "  initial begin\n"
                 "    {>>{u}} = 32'h11223344;\n"
                 "    $display(\"%0d %h %h\", u.d.size(), u.d[1], u.c);\n"
                 "    {>>{v}} = 24'h556677;\n"
                 "    $display(\"%0d %h %h\", v.d.size(), v.d[0], v.c);\n"
                 "    {>>{c}} = 32'h8899aabb;\n"
                 "    r = c.s;\n"
                 "    $display(\"%0d %h %h\", r.d.size(), r.d[0], r.c);\n"
                 "    {>>{w}} = 40'h0102030405;\n"
                 "    $display(\"%0d %h %h\", w[0].d.size(), w[0].d[0], "
                 "w[0].c);\n"
                 "    $display(\"%h %0d %h\", w[1].n, w[1].d.size(), w[1].c);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 33 44\n2 55 77\n2 99 bb\n1 02 03\n04 0 05\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, APropertyNamedBareOrSelectedTakesItsBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class B; byte g; endclass\n"
          "  class C extends B;\n"
          "    static byte s;\n"
          "    byte a, b, q[$], d[], f[2]; bit [7:0] v;\n"
          "    function void one(bit [15:0] w); {>>{a, b}} = w; endfunction\n"
          "    function void four(bit [31:0] w); {>>{f, s, g}} = w;\n"
          "    endfunction\n"
          "    function void lists(bit [23:0] w); {>>{q, b}} = w; {>>{d}} = "
          "w;\n"
          "    endfunction\n"
          "    function void parts(bit [15:0] w);\n"
          "      {>>{v[7:4], f[1], v[3:0]}} = w;\n"
          "    endfunction\n"
          "  endclass\n"
          "  C c = new;\n"
          "  byte x, y, z;\n"
          "  initial begin\n"
          "    c.one(16'h1122); c.four(32'h33445566);\n"
          "    $display(\"%h %h %h %h %h %h\", c.a, c.b, c.f[0], c.f[1], "
          "C::s,\n"
          "             c.g);\n"
          "    c.lists(24'h778899);\n"
          "    $display(\"%0d %h %h %0d %h\", c.q.size(), c.q[1], c.b,\n"
          "             c.d.size(), c.d[2]);\n"
          "    c.parts(16'habcd);\n"
          "    $display(\"%h %h %h\", c.v, c.f[0], c.f[1]);\n"
          "    {>>{c.v[7:4], c.f[0], c.v[3:0]}} = 16'h1234;\n"
          "    $display(\"%h %h %h\", c.v, c.f[0], c.f[1]);\n"
          "    {>>{{x, y}, z}} = 24'h010203;\n"
          "    $display(\"%h %h %h\", x, y, z);\n"
          "  end\n"
          "endmodule\n",
          f),
      "11 22 33 44 55 66\n2 88 99 3 99\nad 33 bc\n14 23 bc\n01 02 03\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AnObjectReachingItselfIsReportedAsATarget) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class N; byte v; N next; endclass\n"
                       "  class T; N l, r; endclass\n"
                       "  N a = new, b = new, d = new;\n"
                       "  T two = new;\n"
                       "  initial begin\n"
                       "    two.l = d; two.r = d;\n"
                       "    {>>{two}} = 16'h3344;\n"
                       "    $display(\"%h\", d.v);\n"
                       "    a.next = b; b.next = a;\n"
                       "    {>>{a}} = 16'h1122;\n"
                       "    $display(\"done\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "44\ndone\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the object unpacked into holds a handle to itself",
                            11, "11.4.14.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(StreamingUnpackSim, AMemberOfNoBitStreamTypeTakesNoBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class R; byte a; real r = 1.5; event e; byte b; endclass\n"
                 "  typedef struct { byte a; real r; byte b; } S;\n"
                 "  R r = new;\n"
                 "  S s;\n"
                 "  initial begin\n"
                 "    {>>{r}} = 16'h1122;\n"
                 "    $display(\"%h %0.1f %h\", r.a, r.r, r.b);\n"
                 "    s.r = 2.5;\n"
                 "    {>>{s}} = 16'h3344;\n"
                 "    $display(\"%h %0.1f %h\", s.a, s.r, s.b);\n"
                 "    {>>{r.a, r.r, r.b}} = 16'h5566;\n"
                 "    $display(\"%h %0.1f %h\", r.a, r.r, r.b);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11 1.5 22\n33 2.5 44\n55 1.5 66\n");
  for (const int kLine : {7, 10, 12}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "a target of no bit-stream type is not unpacked into",
                      kLine, "11.4.14.1"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(StreamingUnpackSim, AnArrayOfQueuesIsManyItemsOfVariableSize) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C; byte x[2][$]; byte z; endclass\n"
                 "  byte x[2][$], y[2][], c;\n"
                 "  C o = new;\n"
                 "  initial begin\n"
                 "    x[1] = '{8'h99};\n"
                 "    {>>{x, c}} = 24'h112233;\n"
                 "    $display(\"%0d %h %h %0d %h\", x[0].size(), x[0][0],\n"
                 "             x[0][1], x[1].size(), c);\n"
                 "    {>>{c, y}} = 24'h445566;\n"
                 "    $display(\"%h %0d %h %0d\", c, y[0].size(), y[0][1],\n"
                 "             y[1].size());\n"
                 "    o.x[1].push_back(8'h77);\n"
                 "    {>>{o}} = 24'h010203;\n"
                 "    $display(\"%0d %h %0d %h\", o.x[0].size(), o.x[0][1],\n"
                 "             o.x[1].size(), o.z);\n"
                 "    {>>{o.x, c}} = 16'h0405;\n"
                 "    $display(\"%0d %h %h\", o.x[0].size(), o.x[0][0], c);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 11 22 0 33\n44 2 66 0\n2 02 0 03\n1 04 05\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingUnpackSim, AnAssociativeArrayReachedInAnyWayIsReported) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C; byte n; byte m[int]; byte z; endclass\n"
          "  typedef struct { byte n; byte m[int]; byte z; } S;\n"
          "  class W;\n"
          "    static function void fill();\n"
          "      byte l[int];\n"
          "      l[4] = 8'h04;\n"
          "      {>>{l}} = 8'h99;\n"
          "      $display(\"%0d %h\", l.size(), l[4]);\n"
          "    endfunction\n"
          "  endclass\n"
          "  C o = new;\n"
          "  S s;\n"
          "  byte a, b;\n"
          "  initial begin\n"
          "    o.m[3] = 8'h03; s.m[5] = 8'h05;\n"
          "    {>>{a, o.m, b}} = 16'h1122;\n"
          "    $display(\"%h %0d %h %h\", a, o.m.size(), o.m[3], b);\n"
          "    {>>{o}} = 16'h3344;\n"
          "    $display(\"%h %0d %h %h\", o.n, o.m.size(), o.m[3], o.z);\n"
          "    {>>{s}} = 16'h5566;\n"
          "    $display(\"%h %0d %h %h\", s.n, s.m.size(), s.m[5], s.z);\n"
          "    o.m = {>>{8'h77}};\n"
          "    $display(\"%0d %h\", o.m.size(), o.m[3]);\n"
          "    W::fill();\n"
          "  end\n"
          "endmodule\n",
          f),
      "11 1 03 22\n33 1 03 44\n55 1 05 66\n1 03\n1 04\n");
  for (const int kLine : {8, 17, 19, 21, 23}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "an associative array cannot take the bits of a stream",
                      kLine, "6.24.3"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 5u);
}

TEST(StreamingUnpackSim, AnAssociativeArrayOfHandlesHasItsObjectsFilled) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  class Q; byte v; endclass\n"
                "  class O; Q m[int]; byte z; endclass\n"
                "  Q m[int];\n"
                "  O o = new;\n"
                "  byte z;\n"
                "  initial begin\n"
                "    m[5] = new; m[2] = new; m[3] = null;\n"
                "    {>>{m, z}} = 24'h112233;\n"
                "    $display(\"%h %h %h %0d\", m[2].v, m[5].v, z, m.size());\n"
                "    o.m[9] = m[5]; o.m[1] = m[2];\n"
                "    {>>{o}} = 24'h445566;\n"
                "    $display(\"%h %h %h %0d\", m[2].v, m[5].v, o.z,\n"
                "             o.m.size());\n"
                "  end\n"
                "endmodule\n",
                f),
            "11 22 33 3\n44 55 66 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
