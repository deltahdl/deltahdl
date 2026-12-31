#include <gtest/gtest.h>

#include <cstdint>
#include <string_view>

#include "builders_ast.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_eval_op.h"
#include "helpers_operand_sweep.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "parser/ast_expr.h"
#include "simulator/evaluation.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ConcatenationSim, PartSelectOnConcatRhsFullPipeline) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [3:0] a, b;\n"
                      "  logic [3:0] result;\n"
                      "  initial begin\n"
                      "    a = 4'hA;\n"
                      "    b = 4'h5;\n"
                      "    result = {a, b}[5:2];\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            0x9u);
}

TEST(ConcatenationSim, BitSelectOnConcatRhsFullPipeline) {
  const char* src =
      "module t;\n"
      "  logic [3:0] a, b;\n"
      "  logic b7, b0, b4;\n"
      "  initial begin\n"
      "    a = 4'hA;\n"
      "    b = 4'h5;\n"
      "    b7 = {a, b}[7];\n"
      "    b0 = {a, b}[0];\n"
      "    b4 = {a, b}[4];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "b7"), 1u);
  EXPECT_EQ(RunAndGet(src, "b0"), 1u);
  EXPECT_EQ(RunAndGet(src, "b4"), 0u);
}

TEST(ConcatenationSim, LhsConcatDistributesToScalarTargets) {
  const char* src =
      "module t;\n"
      "  logic log1, log2, log3;\n"
      "  logic [2:0] r;\n"
      "  initial begin\n"
      "    {log1, log2, log3} = 3'b101;\n"
      "    r = {log1, log2, log3};\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "r"), 0b101u);
  EXPECT_EQ(RunAndGet(src, "log1"), 1u);
  EXPECT_EQ(RunAndGet(src, "log2"), 0u);
  EXPECT_EQ(RunAndGet(src, "log3"), 1u);
}

TEST(EvalOp, ConcatXZPropagation) {
  SimFixture f;

  MakeVar4(f, "ca", 4, 0b1001, 0b0101);

  auto* bv = f.ctx.CreateVariable("cb", 4);
  bv->value = MakeLogic4VecVal(f.arena, 4, 0b0101);

  auto* concat = f.arena.Create<Expr>();
  concat->kind = ExprKind::kConcatenation;
  concat->elements.push_back(MakeId(f.arena, "ca"));
  concat->elements.push_back(MakeId(f.arena, "cb"));

  auto result = EvalExpr(concat, f.ctx, f.arena);
  EXPECT_EQ(result.width, 8u);

  EXPECT_EQ(result.words[0].aval, 0x95u);
  EXPECT_EQ(result.words[0].bval, 0x50u);
}

TEST(EvalOp, ConcatWidthIsSumOfElements) {
  SimFixture f;

  auto* va = f.ctx.CreateVariable("a", 8);
  va->value = MakeLogic4VecVal(f.arena, 8, 0xAB);

  auto* vb = f.ctx.CreateVariable("b", 4);
  vb->value = MakeLogic4VecVal(f.arena, 4, 0xC);

  auto* concat = f.arena.Create<Expr>();
  concat->kind = ExprKind::kConcatenation;
  concat->elements.push_back(MakeId(f.arena, "a"));
  concat->elements.push_back(MakeId(f.arena, "b"));

  auto result = EvalExpr(concat, f.ctx, f.arena);
  EXPECT_EQ(result.width, 12u);
  EXPECT_EQ(result.ToUint64(), 0xABCu);
}

TEST(ConcatenationSim, LhsConcatInAFunctionBodyDistributesToScalarTargets) {
  const char* src =
      "module t;\n"
      "  logic log1, log2, log3;\n"
      "  function void put();\n"
      "    {log1, log2, log3} = 3'b101;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    log1 = 0; log2 = 0; log3 = 0;\n"
      "    put();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "log1"), 1u);
  EXPECT_EQ(RunAndGet(src, "log2"), 0u);
  EXPECT_EQ(RunAndGet(src, "log3"), 1u);
}

TEST(ConcatenationSim, LhsConcatInATaskBodyTakesTheCarryOut) {
  const char* src =
      "module t;\n"
      "  logic [15:0] a, b;\n"
      "  logic carry;\n"
      "  logic [15:0] acc;\n"
      "  task add();\n"
      "    {carry, acc} = a + b;\n"
      "  endtask\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "    carry = 0; acc = 16'hFFFF;\n"
      "    add();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "carry"), 1u);
  EXPECT_EQ(RunAndGet(src, "acc"), 0u);
}

TEST(ConcatenationSim, LhsConcatInAFunctionBodyReachesANestedConcatenation) {
  const char* src =
      "module t;\n"
      "  logic p, q, r;\n"
      "  function void put();\n"
      "    {p, {q, r}} = 3'b101;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    p = 0; q = 0; r = 0;\n"
      "    put();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "p"), 1u);
  EXPECT_EQ(RunAndGet(src, "q"), 0u);
  EXPECT_EQ(RunAndGet(src, "r"), 1u);
}

TEST(ConcatenationSim, LhsConcatInAFunctionBodyWritesOnlyTheBitsASelectNames) {
  const char* src =
      "module t;\n"
      "  logic x;\n"
      "  logic [7:0] v;\n"
      "  function void put();\n"
      "    {x, v[3:0]} = 5'b1_1010;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    x = 0;\n"
      "    v = 8'hF0;\n"
      "    put();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "x"), 1u);
  EXPECT_EQ(RunAndGet(src, "v"), 0xFAu);
}

TEST(ConcatenationSim, LhsConcatSelectElementWakesAnEventControlOnItsVariable) {
  SimFixture f;
  auto* woke = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  logic [7:0] woke;\n"
      "  initial begin\n"
      "    b = 8'hFF;\n"
      "    woke = 8'd0;\n"
      "    #1 a = 8'hF0;\n"
      "    #1 {a[3:0], b} = 12'h9AB;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always @(a) woke = woke + 1;\n"
      "endmodule\n",
      f, "woke");
  ASSERT_NE(woke, nullptr);
  EXPECT_EQ(woke->value.ToUint64(), 2u);
  auto* a = f.ctx.FindVariable("a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 0xF9u);
  auto* b = f.ctx.FindVariable("b");
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(b->value.ToUint64(), 0xABu);
}

TEST(ConcatenationSim,
     LhsConcatWholeVariableElementWakesAnEventControlOnItsVariable) {
  SimFixture f;
  auto* woke = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  logic [7:0] woke;\n"
      "  initial begin\n"
      "    b = 8'hFF;\n"
      "    woke = 8'd0;\n"
      "    #1 a = 8'hF0;\n"
      "    #1 {a, b} = 16'hF9AB;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always @(a) woke = woke + 1;\n"
      "endmodule\n",
      f, "woke");
  ASSERT_NE(woke, nullptr);
  EXPECT_EQ(woke->value.ToUint64(), 2u);
  auto* a = f.ctx.FindVariable("a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 0xF9u);
}

TEST(ConcatenationSim,
     LhsConcatElementWithOutOfBoundsBitSelectStillReservesItsBit) {
  const char* src =
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    {c, a[9], b} = 17'h1AAC3;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a"), 0x1Au);
  EXPECT_EQ(RunAndGet(src, "b"), 0xC3u);
  EXPECT_EQ(RunAndGet(src, "c"), 0xD5u);
}

TEST(ConcatenationSim,
     LhsConcatWhollyOutOfBoundsPartSelectReservesTheWidthItsIndicesName) {
  const char* src =
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    {c, a[11:9], b} = 19'h6ABC3;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a"), 0x1Au);
  EXPECT_EQ(RunAndGet(src, "b"), 0xC3u);
  EXPECT_EQ(RunAndGet(src, "c"), 0xD5u);
}

TEST(ConcatenationSim,
     LhsConcatPartiallyOutOfBoundsPartSelectWritesOnlyItsInRangeBits) {
  const char* src =
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    {c, a[9:6], b} = 20'hD5AC3;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a"), 0x9Au);
  EXPECT_EQ(RunAndGet(src, "b"), 0xC3u);
  EXPECT_EQ(RunAndGet(src, "c"), 0xD5u);
}

TEST(ConcatenationSim, LhsConcatPackedArrayElementReservesItsElementWidth) {
  const char* src =
      "module t;\n"
      "  logic [3:0][7:0] pa;\n"
      "  logic [7:0] b, c;\n"
      "  initial begin\n"
      "    pa = 32'h11223344;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    {c, pa[1], b} = 24'hD57EC3;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "pa"), 0x11227E44u);
  EXPECT_EQ(RunAndGet(src, "b"), 0xC3u);
  EXPECT_EQ(RunAndGet(src, "c"), 0xD5u);
}

TEST(ConcatenationSim, LhsConcatZeroWidthPartSelectElementClaimsNoBits) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  logic [3:0] w;\n"
      "  initial begin\n"
      "    a = 8'h1A;\n"
      "    b = 8'h2B;\n"
      "    c = 8'h3C;\n"
      "    w = 4'd0;\n"
      "    {c, a[3 +: w], b} = 18'h2D5C3;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 0x1Au);
  auto* c = f.ctx.FindVariable("c");
  ASSERT_NE(c, nullptr);
  EXPECT_EQ(c->value.ToUint64(), 0xD5u);
  auto* b = f.ctx.FindVariable("b");
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(b->value.ToUint64(), 0xC3u);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "indexed part-select width must be a constant expression", 9, "11.5.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "zero-width part-select is not allowed", 9,
                            "11.5.1"));
}

TEST(ConcatenationSim, LhsConcatSelectElementSizesTheRhsContextByItsOwnWidth) {
  const char* src =
      "module t;\n"
      "  logic [7:0] m, n, d;\n"
      "  logic [7:0] x, y;\n"
      "  initial begin\n"
      "    m = 8'd200;\n"
      "    n = 8'd200;\n"
      "    d = 8'd7;\n"
      "    x = 8'hE0;\n"
      "    y = 8'h3C;\n"
      "    {x[3:0], y} = m * n / d;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "x"), 0xE1u);
  EXPECT_EQ(RunAndGet(src, "y"), 0xC0u);
}

TEST(ConcatenationSim,
     LhsConcatSelectElementWritesItsWindowWhereverTheBoundaryFalls) {
  const char* src =
      "module t;\n"
      "  logic [7:0] s, u;\n"
      "  logic [7:0] hi, lo;\n"
      "  initial begin\n"
      "    s = 8'd200;\n"
      "    u = 8'd200;\n"
      "    hi = 8'h3C;\n"
      "    lo = 8'hCB;\n"
      "    {hi, lo[5:2]} = s * u >> 4;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "lo"), 0xD3u);
  EXPECT_EQ(RunAndGet(src, "hi"), 0x0Cu);
}

TEST(ConcatenationSim,
     LhsConcatOfWholeVariablesSizesTheRhsContextTheSameEitherWay) {
  const char* src =
      "module t;\n"
      "  logic [7:0] m, n, d;\n"
      "  logic [7:0] p, q;\n"
      "  initial begin\n"
      "    m = 8'd200;\n"
      "    n = 8'd200;\n"
      "    d = 8'd7;\n"
      "    p = 8'hAA;\n"
      "    q = 8'h55;\n"
      "    {p, q} = m * n / d;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "p"), 0x16u);
  EXPECT_EQ(RunAndGet(src, "q"), 0x52u);
}

TEST(ConcatenationSim, LhsConcatZeroWidthPartSelectElementNames11_5_1) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] top, low;\n"
      "  logic [3:0] n;\n"
      "  initial begin\n"
      "    low = 8'h4D;\n"
      "    top = 8'h5E;\n"
      "    n = 4'd0;\n"
      "    {top, low[5 -: n]} = 12'h6F7;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto before_run = f.diag.Diagnostics().size();
  LowerAndRun(design, f);
  EXPECT_NE(FindDiagFrom(f, before_run, "zero-width part-select"), nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "zero-width part-select is not allowed", 8,
                            "11.5.1"));
  auto* top = f.ctx.FindVariable("top");
  ASSERT_NE(top, nullptr);
  EXPECT_EQ(top->value.ToUint64(), 0xF7u);
  auto* low = f.ctx.FindVariable("low");
  ASSERT_NE(low, nullptr);
  EXPECT_EQ(low->value.ToUint64(), 0x4Du);
}

TEST(ConcatenationSim, LhsConcatUnknownBoundPartSelectElementReportsNothing) {
  SimFixture f;
  auto* mid = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] hi, mid, lo;\n"
      "  logic [3:0] msb;\n"
      "  initial begin\n"
      "    mid = 8'h6C;\n"
      "    msb = 4'bxxxx;\n"
      "    {hi, mid[msb:0], lo} = 16'hD5C3;\n"
      "  end\n"
      "endmodule\n",
      f, "mid");
  ASSERT_NE(mid, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "non-indexed part-select bounds shall be constant "
                            "expressions",
                            7, "11.5.1"));
  EXPECT_EQ(FindDiag(f, "zero-width part-select"), nullptr);
  EXPECT_EQ(mid->value.ToUint64(), 0x6Cu);
  auto* hi = f.ctx.FindVariable("hi");
  ASSERT_NE(hi, nullptr);
  EXPECT_EQ(hi->value.ToUint64(), 0xD5u);
}

TEST(ConcatenationSim, LhsConcatWritesAnUnpackedArrayElement) {
  const char* src =
      "module t;\n"
      "  logic [7:0] out [0:3];\n"
      "  logic [7:0] b;\n"
      "  logic [7:0] r;\n"
      "  initial begin\n"
      "    out[1] = 8'h11;\n"
      "    {out[1], b} = 16'hABCD;\n"
      "    r = out[1];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "r"), 0xABu);
  EXPECT_EQ(RunAndGet(src, "b"), 0xCDu);
}

TEST(ConcatenationSim, LhsConcatWritesAQueueElement) {
  const char* src =
      "module t;\n"
      "  logic [7:0] qu [$];\n"
      "  logic [7:0] b;\n"
      "  logic [7:0] r;\n"
      "  initial begin\n"
      "    qu.push_back(8'h11);\n"
      "    {qu[0], b} = 16'hABCD;\n"
      "    r = qu[0];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "r"), 0xABu);
  EXPECT_EQ(RunAndGet(src, "b"), 0xCDu);
}

TEST(ConcatenationSim, LhsConcatWritesAnElementOfAQueueOrMapOfArrays) {
  const char* src =
      "module t;\n"
      "  logic [7:0] qu [$][2];\n"
      "  logic [7:0] aa [string][2];\n"
      "  logic [7:0] b, c, r, s, u;\n"
      "  initial begin\n"
      "    qu.push_back('{8'h11, 8'h22});\n"
      "    aa[\"k\"] = '{8'h33, 8'h44};\n"
      "    {qu[0][1], b} = 16'hABCD;\n"
      "    {aa[\"k\"][1], c} = 16'h5E6F;\n"
      "    r = qu[0][1];\n"
      "    s = aa[\"k\"][1];\n"
      "    u = qu[0][0];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "r"), 0xABu);
  EXPECT_EQ(RunAndGet(src, "b"), 0xCDu);
  EXPECT_EQ(RunAndGet(src, "s"), 0x5Eu);
  EXPECT_EQ(RunAndGet(src, "c"), 0x6Fu);
  EXPECT_EQ(RunAndGet(src, "u"), 0x11u);
}

TEST(ConcatenationSim, LhsConcatStillWritesAPackedSelectInPlace) {
  const char* src =
      "module t;\n"
      "  logic [7:0] a;\n"
      "  logic [7:0] b;\n"
      "  initial begin\n"
      "    a = 8'hF0;\n"
      "    {a[3:0], b} = 12'hABC;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a"), 0xFAu);
  EXPECT_EQ(RunAndGet(src, "b"), 0xBCu);
}

TEST(ConcatenationSim,
     DISABLED_AConcatenationOfAGenerateBlocksNetsTakesTheBitsOfEach) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  wire n; wire [3:0] q;\n"
          "  if (1) begin : gi\n"
          "    wire a, b, c, a2; wire [3:0] w; wire [3:0] n; wire q;\n"
          "    wire x, y, z;\n"
          "    assign {a, b, c} = 3'b101;\n"
          "    assign {w, a2} = 5'b1100_1;\n"
          "    assign {n, q} = 5'b1010_1;\n"
          "    assign {x, {y, z}} = 3'b011;\n"
          "  end\n"
          "  case (1)\n"
          "    1: begin : gc\n"
          "      wire a, b; wire [3:0] w;\n"
          "      assign {a, w, b} = 6'b1_0110_0;\n"
          "    end\n"
          "  endcase\n"
          "  for (genvar i = 0; i < 1; i++) begin : gl\n"
          "    wire a, b; wire [3:0] w;\n"
          "    assign {w, a, b} = 6'b0011_10;\n"
          "  end\n"
          "  initial #1 begin\n"
          "    $display(\"%b%b%b %b%b %b%b %b%b%b\", gi.a, gi.b, gi.c, gi.w,\n"
          "             gi.a2, gi.n, gi.q, gi.x, gi.y, gi.z);\n"
          "    $display(\"%b %b %b | %b %b %b\", gc.a, gc.w, gc.b, gl[0].w,\n"
          "             gl[0].a, gl[0].b);\n"
          "  end\n"
          "endmodule\n",
          f),
      "101 11001 10101 011\n1 0110 0 | 0011 1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConcatenationSim,
     DISABLED_AGenerateBlocksScalarNetShadowingAModuleVectorTakesOneBit) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  wire [3:0] s;\n"
                       "  if (1) begin : g\n"
                       "    wire s; wire [3:0] v;\n"
                       "    assign {v, s} = 5'b0110_1;\n"
                       "  end\n"
                       "  initial #1 $display(\"%b %b\", g.v, g.s);\n"
                       "endmodule\n",
                       f),
            "0110 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConcatenationSim, AGenerateBlocksNetOnTheRightIsWidenedOrUsedAsItStands) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  if (1) begin : g\n"
                 "    wire [3:0] r1, r2;\n"
                 "    wire [1:0] src2 = 2'b11; wire [3:0] src4 = 4'b1001;\n"
                 "    assign r1 = src2;\n"
                 "    assign r2 = src4;\n"
                 "  end\n"
                 "  initial #1 $display(\"%b %b\", g.r1, g.r2);\n"
                 "endmodule\n",
                 f),
      "0011 1001\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConcatenationSim, LhsConcatGivesASelectWithinARowsElementItsOwnBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [15:0] qq [$][$];\n"
                 "  logic [15:0] dd [][];\n"
                 "  logic [15:0] qa [$][2];\n"
                 "  logic [15:0] qm [$][2][3];\n"
                 "  logic [15:0] fq [2][$];\n"
                 "  logic [15:0] fm [2][2][$];\n"
                 "  logic [15:0] fa [2][$][2];\n"
                 "  logic [7:0] b;\n"
                 "  initial begin\n"
                 "    qq.push_back('{16'h1234, 16'h5678});\n"
                 "    {b, qq[0][1][11:4]} = 16'hABCD;\n"
                 "    $display(\"%h %h %h\", b, qq[0][0], qq[0][1]);\n"
                 "    dd = new[1]; dd[0] = new[2]; dd[0][1] = 16'h1111;\n"
                 "    {b, dd[0][1][3:0]} = 12'h9A7;\n"
                 "    $display(\"%h %h\", b, dd[0][1]);\n"
                 "    qa.push_back('{16'h2222, 16'h3333});\n"
                 "    {b, qa[0][1][15:8]} = 16'h1E2F;\n"
                 "    $display(\"%h %h %h\", b, qa[0][0], qa[0][1]);\n"
                 "    qm.push_back('{'{1, 2, 3}, '{4, 5, 16'h4444}});\n"
                 "    {b, qm[0][1][2][7]} = 9'h0F1;\n"
                 "    $display(\"%h %h\", b, qm[0][1][2]);\n"
                 "    fq[1].push_back(16'h5555);\n"
                 "    {b, fq[1][0][7:0]} = 16'h6B7C;\n"
                 "    $display(\"%h %h\", b, fq[1][0]);\n"
                 "    fm[1][0].push_back(16'h6666);\n"
                 "    {b, fm[1][0][0][11:8]} = 12'hD39;\n"
                 "    $display(\"%h %h\", b, fm[1][0][0]);\n"
                 "    fa[1].push_back('{16'h7777, 16'h8888});\n"
                 "    {b, fa[1][0][1][7:4]} = 12'h5A3;\n"
                 "    $display(\"%h %h %h\", b, fa[1][0][0], fa[1][0][1]);\n"
                 "    {b, qq[0][0], qa[0][0]} = 40'h01_2345_6789;\n"
                 "    $display(\"%h %h %h\", b, qq[0][0], qa[0][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "ab 1234 5cd8\n"
      "9a 1117\n"
      "1e 2222 2f33\n"
      "78 44c4\n"
      "6b 557c\n"
      "d3 6966\n"
      "5a 7777 8838\n"
      "01 2345 6789\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConcatenationSim, LhsConcatGivesASelectWithinAMapsRowItsOwnBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [15:0] aq [string][$];\n"
                 "  logic [15:0] af [string][2];\n"
                 "  logic [15:0] aa [int][string];\n"
                 "  logic [7:0] b;\n"
                 "  initial begin\n"
                 "    aq[\"k\"].push_back(16'h1234);\n"
                 "    {b, aq[\"k\"][0][11:4]} = 16'hABCD;\n"
                 "    $display(\"%h %h\", b, aq[\"k\"][0]);\n"
                 "    af[\"k\"] = '{16'h2222, 16'h3333};\n"
                 "    {b, af[\"k\"][1][3:0]} = 12'h9A7;\n"
                 "    $display(\"%h %h %h\", b, af[\"k\"][0], af[\"k\"][1]);\n"
                 "    aa[3][\"m\"] = 16'h4444;\n"
                 "    {b, aa[3][\"m\"][15:8]} = 16'h1E2F;\n"
                 "    $display(\"%h %h\", b, aa[3][\"m\"]);\n"
                 "    {b, aa[3][\"m\"]} = 24'h01_2345;\n"
                 "    $display(\"%h %h\", b, aa[3][\"m\"]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "ab 1cd4\n"
      "9a 2222 3337\n"
      "1e 2f44\n"
      "01 2345\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConcatenationSim, LhsConcatGivesAWholeElementOfARowAllOfItsBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [15:0] dd [][];\n"
                 "  logic [15:0] qm [$][2][3];\n"
                 "  logic [15:0] aq [string][$];\n"
                 "  logic [15:0] af [string][2];\n"
                 "  logic [15:0] fq [2][$];\n"
                 "  logic [7:0] b;\n"
                 "  initial begin\n"
                 "    dd = new[1]; dd[0] = new[2]; dd[0][0] = 16'h1111;\n"
                 "    qm.push_back('{'{1, 2, 3}, '{4, 5, 6}});\n"
                 "    aq[\"k\"].push_back(16'h2222);\n"
                 "    aq[\"k\"].push_back(16'h3333);\n"
                 "    af[\"k\"] = '{16'h4444, 16'h5555};\n"
                 "    fq[1].push_back(16'h6666);\n"
                 "    fq[1].push_back(16'h7777);\n"
                 "    {b, dd[0][1], qm[0][1][2]} = 40'h01_2345_6789;\n"
                 "    $display(\"%h %h %h %h %h\", b, dd[0][0], dd[0][1],\n"
                 "             qm[0][1][1], qm[0][1][2]);\n"
                 "    {b, aq[\"k\"][0], af[\"k\"][1]} = 40'h9A_BCDE_F012;\n"
                 "    $display(\"%h %h %h %h %h\", b, aq[\"k\"][0], "
                 "aq[\"k\"][1],\n"
                 "             af[\"k\"][0], af[\"k\"][1]);\n"
                 "    {b, fq[1][0]} = 24'h34_5678;\n"
                 "    $display(\"%h %h %h\", b, fq[1][0], fq[1][1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "01 1111 2345 0005 6789\n"
      "9a bcde 3333 4444 f012\n"
      "34 5678 7777\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kWideTarget = "logic [11:0] y";

TEST(ConcatenationSim, AnAssignmentPlacesEachOperandAboveTheNext) {
  constexpr std::string_view kShorter = "logic [3:0] a; logic [1:0] b";
  ExpectAssignSweepTo(kWideTarget, kShorter, "{a, b}", 4,
                      [](uint64_t a, uint64_t b) { return (a << 2U) | b; });
  ExpectAssignSweepTo(kWideTarget, kShorter, "{a, 2'b10}", 1,
                      [](uint64_t a, uint64_t) { return (a << 2U) | 2U; });
  ExpectAssignSweepTo(
      kWideTarget, kShorter, "{a, {b, 1'b1}}", 4,
      [](uint64_t a, uint64_t b) { return (a << 3U) | (b << 1U) | 1U; });
}

TEST(ConcatenationSim, AnOperatorsOperandHasTheLengthAndSignItHasAlone) {
  constexpr std::string_view kShorter = "logic [3:0] a; logic [1:0] b";
  ExpectAssignSweepTo(
      kWideTarget, "logic signed [3:0] a, b", "{a >>> 1, 4'b0}", 1,
      [](uint64_t a, uint64_t) { return ((a >> 1U) | (a & 0x8U)) << 4U; });
  ExpectAssignSweepTo(kWideTarget, kShorter, "{a | b, 1'b0}", 4,
                      [](uint64_t a, uint64_t b) { return (a | b) << 1U; });
  ExpectAssignSweepTo(
      kWideTarget, kShorter, "{a + b, a}", 4,
      [](uint64_t a, uint64_t b) { return (((a + b) & 0xFU) << 4U) | a; });
  ExpectAssignSweepTo(kWideTarget, kShorter, "{~a, 1'b0}", 1,
                      [](uint64_t a, uint64_t) { return (~a & 0xFU) << 1U; });
  ExpectAssignSweepTo(
      kWideTarget, kShorter, "{b ? a : 2'b00, 1'b0}", 4,
      [](uint64_t a, uint64_t b) { return b != 0 ? a << 1U : 0; });
}

TEST(ConcatenationSim, ATruthValueIsOneBitLong) {
  constexpr std::string_view kPair = "logic [3:0] a, b";
  ExpectAssignSweepTo(
      kWideTarget, kPair, "{!a, a}", 1,
      [](uint64_t a, uint64_t) { return (uint64_t{a == 0} << 4U) | a; });
  ExpectAssignSweepTo(
      kWideTarget, kPair, "{a == b, a}", 16,
      [](uint64_t a, uint64_t b) { return (uint64_t{a == b} << 4U) | a; });
  ExpectAssignSweepTo(kWideTarget, kPair, "{a && b, a}", 16,
                      [](uint64_t a, uint64_t b) {
                        return (uint64_t{a != 0 && b != 0} << 4U) | a;
                      });
}

TEST(ConcatenationSim, ASelectOfAConcatenationCrossesItsOperands) {
  ExpectInputSweep(
      "  logic [1:0] a, b;\n"
      "  wire [1:0] y = {a, b}[2:1];\n",
      "{b, a}", 16, [](uint64_t v) { return ((v & 1U) << 1U) | (v >> 3U); });
}

}  // namespace
