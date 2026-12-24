#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_stream_unpack_ab.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

static void RunStreamUnpackIntoByteQueue(SimFixture& f, const std::string& src,
                                         uint64_t elem0, uint64_t elem1) {
  auto* design = ElaborateSrc(src, f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* queue = f.ctx.FindQueue("q");
  ASSERT_NE(queue, nullptr);
  ASSERT_EQ(queue->elements.size(), 2u);
  EXPECT_EQ(queue->elements[0].ToUint64(), elem0);
  EXPECT_EQ(queue->elements[1].ToUint64(), elem1);
}

TEST(StreamingOperatorSim, PackProducesUserSpecifiedOrder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] dst;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    a = 8'h12;\n"
      "    b = 8'h34;\n"
      "    dst = {>> {a, b}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x1234u);
}

TEST(StreamingOperatorSim, LhsStreamingConcatUnpacks) {
  SimFixture f;
  RunStreamUnpackAbcdIntoAB(f,
                            "module t;\n"
                            "  logic [7:0] a, b;\n"
                            "  logic [15:0] src;\n"
                            "  initial begin\n"
                            "    src = 16'hABCD;\n"
                            "    {>> {a, b}} = src;\n"
                            "  end\n"
                            "endmodule\n");
}

TEST(StreamingOperatorSim, TargetWiderThanStreamZeroPadsOnRight) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [31:0] dst;\n"
      "  logic [7:0] a;\n"
      "  initial begin\n"
      "    a = 8'hFF;\n"
      "    dst = {>> {a}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xFF000000u);
}

TEST(StreamingOperatorSim, TargetNarrowerThanStreamErrors) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] dst;\n"
      "  logic [15:0] a;\n"
      "  initial begin\n"
      "    a = 16'hABCD;\n"
      "    dst = {>> {a}};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wider than the fixed-size target", 6, "11.4.14"));
}

TEST(StreamingOperatorSim, QueueTargetResizesToFitStream) {
  SimFixture f;
  RunStreamUnpackIntoByteQueue(f,
                               "module t;\n"
                               "  byte q[$];\n"
                               "  logic [15:0] src;\n"
                               "  initial begin\n"
                               "    src = 16'hABCD;\n"
                               "    q = {>> {src}};\n"
                               "  end\n"
                               "endmodule\n",
                               0xABu, 0xCDu);
}

TEST(StreamingOperatorSim, QueueTargetZeroPadsRemainderOnRight) {
  SimFixture f;
  RunStreamUnpackIntoByteQueue(f,
                               "module t;\n"
                               "  byte q[$];\n"
                               "  logic [11:0] src;\n"
                               "  initial begin\n"
                               "    src = 12'hABC;\n"
                               "    q = {>> {src}};\n"
                               "  end\n"
                               "endmodule\n",
                               0xABu, 0xC0u);
}

TEST(StreamingOperatorSim, DynamicArrayTargetResizesToFitStream) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  byte dyn[];\n"
      "  logic [15:0] src;\n"
      "  int n;\n"
      "  byte e0, e1;\n"
      "  initial begin\n"
      "    src = 16'hABCD;\n"
      "    dyn = {>> {src}};\n"
      "    n = dyn.size;\n"
      "    e0 = dyn[0];\n"
      "    e1 = dyn[1];\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* n = f.ctx.FindVariable("n");
  auto* e0 = f.ctx.FindVariable("e0");
  auto* e1 = f.ctx.FindVariable("e1");
  ASSERT_NE(n, nullptr);
  ASSERT_NE(e0, nullptr);
  ASSERT_NE(e1, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 2u);
  EXPECT_EQ(e0->value.ToUint64(), 0xABu);
  EXPECT_EQ(e1->value.ToUint64(), 0xCDu);
}

TEST(StreamingOperatorSim, FourStateBitsPreservedThroughPack) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a;\n"
      "  logic [3:0] b;\n"
      "  logic [7:0] dst;\n"
      "  initial begin\n"
      "    a = 4'h5;\n"
      "    b = 4'b00x0;\n"
      "    dst = {>> {a, b}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(var->value.IsKnown());
}

TEST(StreamingOperatorSim, BitStreamCastOfStreaming) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  logic [31:0] b;\n"
      "  initial begin\n"
      "    a = 8'hAB;\n"
      "    b = int'({>> {a}});\n"
      "  end\n"
      "endmodule\n",
      f, "b");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
}

TEST(StreamingOperatorSim, TwoStatePackProducesKnownStream) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [7:0] a, b;\n"
      "  logic [15:0] dst;\n"
      "  initial begin\n"
      "    a = 8'h12;\n"
      "    b = 8'h34;\n"
      "    dst = {>> {a, b}};\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0x1234u);
}

TEST(StreamingOperatorSim, NarrowTargetErrorNames11_4_14) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [3:0] dst;\n"
      "  logic [15:0] wide;\n"
      "  initial begin\n"
      "    wide = 16'h1234;\n"
      "    dst = {>> {wide}};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wider than the fixed-size target", 6, "11.4.14"));
}

TEST(StreamingOperatorSim,
     DeclarationInitializerStreamIsLeftAlignedInAWiderLocal) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a = 1, b = 2, c = 3;\n"
      "  bit [127:0] out;\n"
      "  initial begin\n"
      "    static bit [127:0] d = {<< 32 {a, b, c}};\n"
      "    out = d;\n"
      "  end\n"
      "endmodule\n",
      f, "out");
  ASSERT_NE(var, nullptr);
  ASSERT_EQ(var->value.nwords, 2u);
  EXPECT_EQ(var->value.words[1].aval,
            uint64_t{0x00000003} << 32U | 0x00000002U);
  EXPECT_EQ(var->value.words[0].aval, uint64_t{0x00000001} << 32U);
}

TEST(StreamingOperatorSim,
     DeclarationInitializerStreamWiderThanTheLocalErrors) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int a = 1, b = 2, c = 3;\n"
      "  initial begin\n"
      "    static int d = {<<{a, b, c}};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "wider than the fixed-size target", 4, "11.4.14"));
}

TEST(StreamingOperatorSim,
     ModuleScopeInitializerStreamIsLeftAlignedInAWiderVariable) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a = 1, b = 2, c = 3;\n"
      "  bit [127:0] m = {<< 32 {a, b, c}};\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(var, nullptr);
  ASSERT_EQ(var->value.nwords, 2u);
  EXPECT_EQ(var->value.words[1].aval,
            uint64_t{0x00000003} << 32U | 0x00000002U);
  EXPECT_EQ(var->value.words[0].aval, uint64_t{0x00000001} << 32U);
}

TEST(StreamingConcatSim, StreamLeftAlignsInEveryFixedSizeTarget) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  wire [15:0] w;\n"
                       "  wire [3:0] n;\n"
                       "  bit [15:0] m [2];\n"
                       "  struct packed { bit [15:0] f; } s;\n"
                       "  assign w = {>> {8'hAB}};\n"
                       "  assign n = {>> {8'hAB}};\n"
                       "  initial begin\n"
                       "    m[0] = {>> {8'hAB}};\n"
                       "    s.f = {>> {8'hAB}};\n"
                       "    #1 $display(\"%h %h %h\", w, m[0], s.f);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "ab00 ab00 ab00\n");
  EXPECT_GE(f.diag.ErrorCount(), 1u);
}

TEST(StreamingConcatSim, EmptyStreamAndTwoStateQueueElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  byte a[$], b[$];\n"
                 "  bit [7:0] q[$], u[$];\n"
                 "  initial begin\n"
                 "    b = '{1, 2};\n"
                 "    b = {>> {a}};\n"
                 "    q = {>> {8'hx1}};\n"
                 "    u = '{0, 0};\n"
                 "    {>> {u}} = 16'hxx01;\n"
                 "    $display(\"%0d %h %h %h\", b.size(), q[0], u[0], u[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 01 00 01\n");
}

TEST(StreamingConcatSim, StreamFillsAFixedUnpackedArrayLeftToRight) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  int pa [2];\n"
                 "endpackage\n"
                 "module u;\n"
                 "  int ua [2];\n"
                 "endmodule\n"
                 "module t;\n"
                 "  u inst();\n"
                 "  int a [3];\n"
                 "  byte b [4];\n"
                 "  int m [2][2];\n"
                 "  int w [4];\n"
                 "  int d [1:0];\n"
                 "  logic [7:0] la [2];\n"
                 "  bit [7:0] ba [2];\n"
                 "  bit [95:0] v;\n"
                 "  string st [2];\n"
                 "  int x [2][$];\n"
                 "  initial begin\n"
                 "    v = {32'd1, 32'd2, 32'd3};\n"
                 "    a = {>>{v}};\n"
                 "    b = {<<8{32'h11223344}};\n"
                 "    m = {>>{v, 32'd4}};\n"
                 "    $display(\"%0d %0d %0d %h %h %h %h\", a[0], a[1], a[2], "
                 "b[0], b[1], b[2], b[3]);\n"
                 "    m[1] = {>>{64'h0000000500000006}};\n"
                 "    $display(\"%0d %0d %0d %0d\", m[0][0], m[0][1], m[1][0], "
                 "m[1][1]);\n"
                 "    w = {>>{32'd7, 32'd8}};\n"
                 "    d = {>>{32'd9, 32'd10}};\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", w[0], w[1], w[2], "
                 "w[3], d[1], d[0]);\n"
                 "    la = {>>{8'hx3, 8'h1z}};\n"
                 "    ba = {>>{8'hx3, 8'h1z}};\n"
                 "    $display(\"%h %h %h %h\", la[0], la[1], ba[0], ba[1]);\n"
                 "    p::pa = {>>{64'h0000000b0000000c}};\n"
                 "    inst.ua = {>>{64'h0000000d0000000e}};\n"
                 "    $display(\"%0d %0d %0d %0d\", p::pa[0], p::pa[1], "
                 "inst.ua[0], inst.ua[1]);\n"
                 "    st[1] = \"zz\";\n"
                 "    x[1] = '{9};\n"
                 "    st = {>>{\"ab\"}};\n"
                 "    x = {>>{64'h0000000500000006}};\n"
                 "    $display(\"%s %0d %0d %0d %0d\", st[0], st[1].len(), "
                 "x[0].size(), x[1].size(), x[0][1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 2 3 44 33 22 11\n1 2 5 6\n7 8 0 0 9 10\nx3 1z 03 10\n"
      "11 12 13 14\nab 0 2 0 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingConcatSim, StreamFillsTheFirstStringQueueOfAFixedArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string sq [2][$];\n"
                       "  initial begin\n"
                       "    sq[1] = '{\"z\"};\n"
                       "    sq = {>>{16'h6162}};\n"
                       "    $display(\"%0d %s %0d\", sq[0].size(), sq[0][0], "
                       "sq[1].size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 ab 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingConcatSim, StreamFillsAClassArrayPropertyLeftToRight) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C;\n"
          "    int ca [3];\n"
          "    static int sa [3];\n"
          "    int cm [2][2];\n"
          "    bit [7:0] cb [2];\n"
          "    int cd [];\n"
          "    int cq [$];\n"
          "    function void f(bit [95:0] s); ca = {>>{s}}; endfunction\n"
          "  endclass\n"
          "  C c;\n"
          "  int x [2][$];\n"
          "  bit [95:0] v;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    v = {32'd1, 32'd2, 32'd3};\n"
          "    c.ca = {>>{v}};\n"
          "    C::sa = {>>{v}};\n"
          "    $display(\"%0d %0d %0d %0d\", c.ca[0], c.ca[2], C::sa[0], "
          "C::sa[2]);\n"
          "    c.f({32'd4, 32'd5, 32'd6});\n"
          "    $display(\"%0d %0d %0d\", c.ca[0], c.ca[1], c.ca[2]);\n"
          "    c.cm = {>>{v, 32'd4}};\n"
          "    $display(\"%0d %0d %0d %0d\", c.cm[0][0], c.cm[0][1], "
          "c.cm[1][0], c.cm[1][1]);\n"
          "    c.cm[0] = {>>{64'h0000000700000008}};\n"
          "    c.cb = {>>{8'hx3, 8'h1z}};\n"
          "    $display(\"%0d %0d %h %h\", c.cm[0][0], c.cm[0][1], c.cb[0], "
          "c.cb[1]);\n"
          "    c.cd = {>>{v}};\n"
          "    c.cq = {>>{v}};\n"
          "    $display(\"%0d %0d %0d %0d\", c.cd.size(), c.cd[2], "
          "c.cq.size(), c.cq[2]);\n"
          "    c.cd = {>>{16'h0001}};\n"
          "    x[1] = {>>{v}};\n"
          "    $display(\"%0d %0d %0d %0d %0d\", c.cd.size(), c.cd[0], "
          "x[0].size(), x[1].size(), x[1][2]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 3 1 3\n4 5 6\n1 2 3 4\n7 8 03 10\n3 3 3 3\n1 65536 0 3 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StreamingConcatSim, StreamWiderThanAFixedUnpackedArrayIsAnError) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    bit [7:0] cb [2];\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  int n [2];\n"
                       "  int m [2][2];\n"
                       "  bit [95:0] v;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    n = '{1, 2};\n"
                       "    m = '{'{3, 4}, '{5, 6}};\n"
                       "    c.cb = '{7, 8};\n"
                       "    v = {32'd9, 32'd10, 32'd11};\n"
                       "    n = {>>{v}};\n"
                       "    m[0] = {>>{v}};\n"
                       "    c.cb = {>>{24'h0c0d0e}};\n"
                       "    $display(\"%0d %0d %0d %0d %0d %0d\", n[0], n[1], "
                       "m[0][0], m[0][1], c.cb[0], c.cb[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2 3 4 7 8\n");
  for (int line : {15, 16, 17}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "streaming concatenation source is wider than the fixed-size target",
        line, "11.4.14"));
  }
}

TEST(StreamingConcatSim, DeclarationStreamFillsAnUnpackedArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int ia [2] = {>>{64'h0000000700000008}};\n"
          "  int im [2][2] = {>>{128'h00000001000000020000000300000004}};\n"
          "  int iw [3] = {>>{64'h0000000500000006}};\n"
          "  bit [7:0] ib [2] = {>>{8'hx3, 8'h1z}};\n"
          "  int in [1] = {>>{64'h0000000500000006}};\n"
          "  initial begin\n"
          "    automatic int la [2] = {>>{64'h0000000b0000000c}};\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %h %h\", "
          "ia[0], ia[1], im[0][1], im[1][0], iw[0], iw[1], iw[2], la[0], "
          "la[1], ib[0], ib[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "7 8 2 3 5 6 0 11 12 03 10\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "streaming concatenation source is wider than the fixed-size target", 6,
      "11.4.14"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(StreamingConcatSim, StreamInitializesAClassArrayProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C;\n"
          "    int ca [2] = {>>{64'h0000000100000002}};\n"
          "    static int sa [2] = {>>{64'h0000000300000004}};\n"
          "    int cm [2][2] = {>>{128'h00000005000000060000000700000008}};\n"
          "    int cd [] = {>>{96'h00000009000000000000000a}};\n"
          "    bit [7:0] cb [2] = {>>{8'hx3, 8'h1z}};\n"
          "    int cn [1] = {>>{64'h0000000b0000000c}};\n"
          "  endclass\n"
          "  C c;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %h %h\", c.ca[0], "
          "c.ca[1], C::sa[0], C::sa[1], c.cm[0][1], c.cm[1][0], c.cd.size(), "
          "c.cd[2], c.cb[0], c.cb[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 2 3 4 6 7 3 10 03 10\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "streaming concatenation source is wider than the fixed-size target", 8,
      "11.4.14"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(StreamingConcatSim, ContinuousStreamFillsAnUnpackedArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int vs [2];\n"
                 "  assign vs = {>>{64'h0000000500000006}};\n"
                 "  bit [7:0] vt [3];\n"
                 "  logic [3:0] n;\n"
                 "  assign vt = {>>{n, 4'h1, 8'hab}};\n"
                 "  wire [7:0] wa [2];\n"
                 "  assign wa = {>>{16'h1234}};\n"
                 "  wire [7:0] wp [3];\n"
                 "  assign wp = {>>{8'h56}};\n"
                 "  int vn [1];\n"
                 "  assign vn = {>>{64'h0000000b0000000c}};\n"
                 "  wire [7:0] wn [2];\n"
                 "  assign wn = {>>{24'h123456}};\n"
                 "  initial begin\n"
                 "    n = 4'h7;\n"
                 "    #1 $display(\"%0d %0d %h %h %h %h %h %h %h %h\", "
                 "vs[0], vs[1], vt[0], vt[1], vt[2], wa[0], wa[1], wp[0], "
                 "wp[1], wp[2]);\n"
                 "    n = 4'bx01z;\n"
                 "    #1 $display(\"%h\", vt[0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5 6 71 ab 00 12 34 56 00 00\n21\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "streaming concatenation source is wider than the fixed-size target", 12,
      "11.4.14"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "streaming concatenation source is wider than the fixed-size target", 14,
      "11.4.14"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(StreamingConcatSim, StreamFillsAStructureWithDynamicMembersLeftToRight) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package pk;\n"
          "  typedef struct { byte h; byte p []; } d_t;\n"
          "  d_t pd;\n"
          "endpackage\n"
          "module t;\n"
          "  import pk::d_t;\n"
          "  typedef struct { byte h; byte p []; byte t; } m_t;\n"
          "  typedef struct { byte a []; byte b [$]; } two_t;\n"
          "  typedef struct { shortint h; int q [$]; } iq_t;\n"
          "  typedef struct { byte h; string s; } s_t;\n"
          "  typedef struct { d_t in; int k; } o_t;\n"
          "  class C; d_t cd; endclass\n"
          "  d_t d, dz, dw, dn;\n"
          "  d_t ar [2];\n"
          "  d_t a2 [2][2];\n"
          "  m_t m;\n"
          "  two_t tw;\n"
          "  iq_t iq;\n"
          "  s_t s;\n"
          "  o_t o;\n"
          "  C c;\n"
          "  task automatic tk(output byte h, output int n);\n"
          "    d_t l;\n"
          "    l = {>>{24'h313233}};\n"
          "    h = l.p[1]; n = l.p.size();\n"
          "  endtask\n"
          "  initial begin\n"
          "    byte lh; int ln;\n"
          "    c = new;\n"
          "    d = {>>{32'h0A0B0C0D}};\n"
          "    dz = {>>{8'h0A}};\n"
          "    dw = {>>{128'h0102030405060708090A0B0C0D0E0F10}};\n"
          "    ar[1] = {>>{24'hA1A2A3}};\n"
          "    a2[1][0] = {>>{16'hB1B2}};\n"
          "    m = {>>{40'h1112131415}};\n"
          "    tw = {>>{24'h212223}};\n"
          "    iq = {>>{80'h0102_00000003_00000004}};\n"
          "    s = {>>{24'h414243}};\n"
          "    o.in = {>>{24'h010203}};\n"
          "    c.cd = {>>{16'h0506}};\n"
          "    pk::pd = {>>{24'h070809}};\n"
          "    dn <= {>>{24'h414243}};\n"
          "    tk(lh, ln);\n"
          "    #1;\n"
          "    $display(\"%h %0d %h %h %h %0d %h %0d %h\", d.h, d.p.size(), "
          "d.p[0], d.p[2], dz.h, dz.p.size(), dw.h, dw.p.size(), dw.p[14]);\n"
          "    $display(\"%h %0d %h %h %0d %h %h %0d %h %h\", ar[1].h, "
          "ar[1].p.size(), ar[1].p[1], a2[1][0].h, a2[1][0].p.size(), "
          "a2[1][0].p[0], m.h, m.p.size(), m.p[2], m.t);\n"
          "    $display(\"%0d %0d %h %h %0d %0d %h [%s]\", tw.a.size(), "
          "tw.b.size(), tw.a[2], iq.h, iq.q.size(), iq.q[1], s.h, s.s);\n"
          "    $display(\"%h %0d %h %h %0d %h %h %0d %h %h %0d %h %h %0d\", "
          "o.in.h, o.in.p.size(), o.in.p[1], c.cd.h, c.cd.p.size(), "
          "c.cd.p[0], pk::pd.h, pk::pd.p.size(), pk::pd.p[1], dn.h, "
          "dn.p.size(), dn.p[1], lh, ln);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0a 3 0b 0d 0a 0 01 15 10\n"
      "a1 2 a3 b1 1 b2 11 3 14 15\n"
      "3 0 23 0102 2 4 41 [BC]\n"
      "01 2 03 05 1 06 07 2 09 41 2 43 33 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim,
     StreamInitializesAndDrivesAStructureWithDynamicMembers) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef struct { byte h; byte p []; } d_t;\n"
          "  typedef struct { byte h; string s; } s_t;\n"
          "  class C;\n"
          "    d_t cd = {>>{24'h515253}};\n"
          "    static d_t sd = {>>{16'h6162}};\n"
          "  endclass\n"
          "  d_t di = {>>{32'h0A0B0C0D}};\n"
          "  s_t si = {>>{24'h414243}};\n"
          "  d_t dv;\n"
          "  byte src;\n"
          "  assign dv = {>>{8'h71, src, 8'h73}};\n"
          "  C c;\n"
          "  task automatic tk(output byte h, output int n);\n"
          "    d_t l = {>>{24'h313233}};\n"
          "    h = l.p[1]; n = l.p.size();\n"
          "  endtask\n"
          "  initial begin\n"
          "    byte lh; int ln;\n"
          "    c = new;\n"
          "    src = 8'h72;\n"
          "    tk(lh, ln);\n"
          "    #1;\n"
          "    $display(\"%h %0d %h %h [%s] %h %0d %h %h %0d %h %h %0d %h %h "
          "%0d\", di.h, di.p.size(), di.p[2], si.h, si.s, c.cd.h, "
          "c.cd.p.size(), c.cd.p[1], C::sd.h, C::sd.p.size(), C::sd.p[0], "
          "dv.h, dv.p.size(), dv.p[0], lh, ln);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0a 3 0d 41 [BC] 51 2 53 61 1 62 71 2 72 33 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AnAssociativeArrayOfAClassOrPackageTakesNoStream) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  byte m[int] = {>>{16'h1122}};\n"
                       "endpackage\n"
                       "module t;\n"
                       "  class C;\n"
                       "    byte m[int] = {>>{16'h3344}};\n"
                       "    static byte s[string] = {>>{16'h5566}};\n"
                       "    static function void f();\n"
                       "      automatic byte l[int] = {>>{16'h7788}};\n"
                       "      $display(\"%0d\", l.num());\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    $display(\"%0d %0d %0d\", p::m.num(), c.m.num(),\n"
                       "             C::s.num());\n"
                       "    C::f();\n"
                       "    c.m[1] = 8'h01;\n"
                       "    c.m <= {>>{16'h99aa}};\n"
                       "    #1 $display(\"%0d %h\", c.m.num(), c.m[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0 0\n0\n1 01\n");
  for (const int kLine : {2, 6, 7, 9, 20}) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(),
                      "an associative array cannot take the bits of a stream",
                      kLine, "6.24.3"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 5u);
}

TEST(StreamingConcatSim, AStreamWithAPartOfAnElementFillsADynamicStructure) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package pk;\n"
          "  typedef struct { byte h; byte p []; } d_t;\n"
          "  d_t pd;\n"
          "endpackage\n"
          "module t;\n"
          "  import pk::d_t;\n"
          "  typedef struct { byte h; int q [$]; } q_t;\n"
          "  typedef struct { byte h; string s; } s_t;\n"
          "  typedef struct { d_t in; int k; } o_t;\n"
          "  class C; d_t cd = {>>{20'h51525}}; endclass\n"
          "  d_t d, n, a [2], nb, cv, di = {>>{20'h61626}};\n"
          "  q_t q;\n"
          "  s_t s;\n"
          "  o_t o;\n"
          "  C c;\n"
          "  int x [2][$];\n"
          "  logic [19:0] src;\n"
          "  assign cv = {>>{src}};\n"
          "  task automatic tk();\n"
          "    d_t v;\n"
          "    v = {>>{20'h71727}};\n"
          "    $display(\"%h %0d %h %h\", v.h, v.p.size(), v.p[0], v.p[1]);\n"
          "  endtask\n"
          "  initial begin\n"
          "    c = new;\n"
          "    d = {>>{20'h12345}}; n = {>>{4'hA}}; q = {>>{24'h01ffee}};\n"
          "    s = {>>{20'h41424}};\n"
          "    $display(\"%h %0d %h %h %h %0d\", d.h, d.p.size(), d.p[0], "
          "d.p[1], n.h,\n"
          "             n.p.size());\n"
          "    $display(\"%h %0d %h %h [%s]\", q.h, q.q.size(), q.q[0], s.h, "
          "s.s);\n"
          "    a[1] = {>>{12'h818}}; o.k = 5; o.in = {>>{12'h919}};\n"
          "    pk::pd = {>>{12'hb1b}}; nb <= {>>{12'hc1c}}; src = 20'hd1d2d;\n"
          "    x = {>>{40'h00000003FF}};\n"
          "    tk();\n"
          "    #1 $display(\"%h %h %h %h %0d %h %h\", a[1].h, a[1].p[0], "
          "o.in.h,\n"
          "                o.in.p[0], o.k, pk::pd.h, pk::pd.p[0]);\n"
          "    $display(\"%h %h %h %h %h\", nb.h, nb.p[0], cv.h, cv.p[0], "
          "cv.p[1]);\n"
          "    $display(\"%h %h %h %h %h %h\", di.h, di.p[0], di.p[1], c.cd.h, "
          "c.cd.p[0],\n"
          "             c.cd.p[1]);\n"
          "    c.cd = {>>{12'ha1a}};\n"
          "    $display(\"%h %0d %h\", c.cd.h, c.cd.p.size(), c.cd.p[0]);\n"
          "    $display(\"%0d %0d %h %0d\", x[0].size(), x[0][0], x[0][1], "
          "x[1].size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "12 2 34 50 a0 0\n"
      "01 1 ffee0000 41 [B@]\n"
      "71 2 72 70\n"
      "81 80 91 90 5 b1 b0\n"
      "c1 c0 d1 d2 d0\n"
      "61 62 60 51 52 50\n"
      "a1 1 a0\n"
      "2 3 ff000000 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AStreamThatInitializesAPropertyIsLeftAlignedInIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct packed { byte a; byte b; } P;\n"
                       "  typedef struct { byte a; shortint b; } U;\n"
                       "  class C;\n"
                       "    bit [31:0] p = {>>{8'h12}};\n"
                       "    static bit [31:0] s = {>>{8'h34}};\n"
                       "    P k = {>>{8'h56}};\n"
                       "    U u = {>>{8'h78, 8'h9a}};\n"
                       "    string t = {>>{24'h616263}};\n"
                       "  endclass\n"
                       "  C c = new;\n"
                       "  initial begin\n"
                       "    $display(\"%h %h %h\", c.p, C::s, c.k);\n"
                       "    $display(\"%h %h [%s]\", c.u.a, c.u.b, c.t);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "12000000 34000000 5600\n"
            "78 9a00 [abc]\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AStreamThatInitializesAModuleStringSizesTheString) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string s = {>>{24'h616263}};\n"
                       "  initial $display(\"%0d [%s]\", s.len(), s);\n"
                       "endmodule\n",
                       f),
            "3 [abc]\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AStreamWiderThanThePropertyItInitializesIsAnError) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    bit [7:0] p = {>>{16'h1234}};\n"
                       "    static bit [7:0] s = {>>{16'h5678}};\n"
                       "  endclass\n"
                       "  C c = new;\n"
                       "  initial $display(\"done\");\n"
                       "endmodule\n",
                       f),
            "done\n");
  for (const int kLine : {3, 4}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "streaming concatenation source is wider than the fixed-size target",
        kLine, "11.4.14"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(StreamingConcatSim, AStreamAssignedToAQueueOfStringsFillsOneString) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C; string q[$]; endclass\n"
          "  string q[$], d[];\n"
          "  C o = new;\n"
          "  initial begin\n"
          "    q = '{\"x\", \"y\"};\n"
          "    q = {>>{16'h6b6c}}; d = {>>{8'h6d}}; o.q = {>>{24'h6e6f70}};\n"
          "    $display(\"%0d %s %0d %s %0d %s\", q.size(), q[0], d.size(), "
          "d[0],\n"
          "             o.q.size(), o.q[0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 kl 1 m 1 nop\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AStreamAMethodAssignsToAPropertyIsLeftAlignedInIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("bit [15:0] v;\n"
                 "module t;\n"
                 "  typedef struct { byte h; string s; } s_t;\n"
                 "  typedef struct { byte h; byte v [$]; } q_t;\n"
                 "  typedef struct { byte h; byte v []; } d_t;\n"
                 "  class B; bit [15:0] b; endclass\n"
                 "  class C extends B;\n"
                 "    bit [15:0] p, q, r;\n"
                 "    static bit [15:0] s;\n"
                 "    string n;\n"
                 "    s_t u;\n"
                 "    q_t uq;\n"
                 "    d_t ud;\n"
                 "    function void f();\n"
                 "      p = {>>{8'hA1}};\n"
                 "      this.q = {>>{8'hA2}};\n"
                 "      super.b = {>>{8'hA3}};\n"
                 "      s = {>>{8'hA4}};\n"
                 "      n = {>>{16'h4142}};\n"
                 "      u = {>>{24'h414243}};\n"
                 "      uq = {>>{24'h515253}};\n"
                 "      ud = {>>{32'h61626364}};\n"
                 "    endfunction\n"
                 "    task g();\n"
                 "      r = {>>{8'hA5}};\n"
                 "      p <= {>>{8'hA6}};\n"
                 "    endtask\n"
                 "  endclass\n"
                 "  C c = new;\n"
                 "  byte v[2];\n"
                 "  logic [7:0] x, y;\n"
                 "  initial begin\n"
                 "    c.f();\n"
                 "    $display(\"%h %h %h %h [%s] %h [%s]\", c.p, c.q, c.b,\n"
                 "             C::s, c.n, c.u.h, c.u.s);\n"
                 "    $display(\"%h %0d %h %h %0d %h\", c.uq.h,\n"
                 "             c.uq.v.size(), c.uq.v[1], c.ud.h,\n"
                 "             c.ud.v.size(), c.ud.v[2]);\n"
                 "    c.g();\n"
                 "    $unit::v = {>>{8'hA7}};\n"
                 "    {>>{x, y}} <= {>>{16'hA8A9}};\n"
                 "    #1 $display(\"%h %h %h %h %h\", c.r, c.p, $unit::v,\n"
                 "                x, y);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "a100 a200 a300 a400 [AB] 41 [BC]\n"
      "51 2 53 61 3 64\n"
      "a500 a600 a700 a8 a9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StreamingConcatSim, AStreamWiderThanThePropertyAMethodAssignsIsAnError) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    bit [7:0] p;\n"
                 "    function void f();\n"
                 "      p = {>>{16'h1234}};\n"
                 "      this.p = {>>{16'h1234}};\n"
                 "    endfunction\n"
                 "    task g();\n"
                 "      p <= {>>{16'h1234}};\n"
                 "    endtask\n"
                 "  endclass\n"
                 "  C c = new;\n"
                 "  initial begin c.f(); c.g(); #1 $display(\"done\"); end\n"
                 "endmodule\n",
                 f),
      "done\n");
  for (const int kLine : {5, 6, 9}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "streaming concatenation source is wider than the fixed-size target",
        kLine, "11.4.14"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(StreamingOperatorSim, AStreamFillsAStructuresArrayMemberLeftToRight) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct { int v [2]; string t [2]; } s;\n"
                       "  bit [63:0] y = {32'd1, 32'd2};\n"
                       "  bit [39:0] part = {32'd3, 8'h04};\n"
                       "  int q [$] = {4, 5, 6};\n"
                       "  initial begin\n"
                       "    s.v = {>>{y}}; s.t = {>>{16'h4142}};\n"
                       "    $display(\"%0d %0d [%s] [%s]\", s.v[0], s.v[1], "
                       "s.t[0], s.t[1]);\n"
                       "    s.v = {>>{part}}; s.t = {<<8{16'h4142}};\n"
                       "    $display(\"%0d %h [%s] [%s]\", s.v[0], s.v[1], "
                       "s.t[0], s.t[1]);\n"
                       "    s.v = {>>{q}};\n"
                       "    $display(\"%0d %h\", s.v[0], s.v[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2 [AB] []\n3 04000000 [BA] []\n3 04000000\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "streaming concatenation source is wider than the fixed-size target", 11,
      "11.4.14"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
