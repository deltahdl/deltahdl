#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(SignedAndUnsigned, DefaultSignedScalarsCarriedToSimulator) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  byte b;\n"
      "  shortint s;\n"
      "  int i;\n"
      "  longint l;\n"
      "  integer ig;\n"
      "  initial begin b = 0; s = 0; i = 0; l = 0; ig = 0; end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(f.ctx.FindVariable("b")->is_signed);
  EXPECT_TRUE(f.ctx.FindVariable("s")->is_signed);
  EXPECT_TRUE(f.ctx.FindVariable("i")->is_signed);
  EXPECT_TRUE(f.ctx.FindVariable("l")->is_signed);
  EXPECT_TRUE(f.ctx.FindVariable("ig")->is_signed);
}

TEST(SignedAndUnsigned, DefaultUnsignedScalarsCarriedToSimulator) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  time t0;\n"
      "  bit b0;\n"
      "  logic l0;\n"
      "  reg r0;\n"
      "  initial begin t0 = 0; b0 = 0; l0 = 0; r0 = 0; end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_FALSE(f.ctx.FindVariable("t0")->is_signed);
  EXPECT_FALSE(f.ctx.FindVariable("b0")->is_signed);
  EXPECT_FALSE(f.ctx.FindVariable("l0")->is_signed);
  EXPECT_FALSE(f.ctx.FindVariable("r0")->is_signed);
}

TEST(SignedAndUnsigned, PackedArraysOfUnsignedTypesAreUnsigned) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit   [7:0]  ba;\n"
      "  logic [15:0] la;\n"
      "  reg   [3:0]  ra;\n"
      "  initial begin ba = 0; la = 0; ra = 0; end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_FALSE(f.ctx.FindVariable("ba")->is_signed);
  EXPECT_FALSE(f.ctx.FindVariable("la")->is_signed);
  EXPECT_FALSE(f.ctx.FindVariable("ra")->is_signed);
}

TEST(SignedAndUnsigned, DefaultSignedByteSignExtendsAtRuntime) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  byte b;\n"
      "  longint d;\n"
      "  initial begin\n"
      "    b = 8'hFF;\n"
      "    d = b;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* b = f.ctx.FindVariable("b");
  auto* d = f.ctx.FindVariable("d");
  ASSERT_NE(b, nullptr);
  ASSERT_NE(d, nullptr);
  EXPECT_TRUE(b->is_signed);
  EXPECT_EQ(d->value.width, 64u);
  EXPECT_EQ(d->value.ToUint64(), 0xFFFFFFFFFFFFFFFFull);
}

TEST(SignedAndUnsigned, DefaultUnsignedPackedArrayZeroExtendsAtRuntime) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit [7:0] b;\n"
      "  longint d;\n"
      "  initial begin\n"
      "    b = 8'hFF;\n"
      "    d = b;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* b = f.ctx.FindVariable("b");
  auto* d = f.ctx.FindVariable("d");
  ASSERT_NE(b, nullptr);
  ASSERT_NE(d, nullptr);
  EXPECT_FALSE(b->is_signed);
  EXPECT_EQ(d->value.width, 64u);
  EXPECT_EQ(d->value.ToUint64(), 0x00000000000000FFull);
}

TEST(SignedAndUnsigned, ExplicitSignedOverrideObservedAtRuntime) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit signed [3:0] src;\n"
      "  int dst;\n"
      "  initial begin\n"
      "    src = 4'b1111;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* src = f.ctx.FindVariable("src");
  auto* dst = f.ctx.FindVariable("dst");
  ASSERT_NE(src, nullptr);
  ASSERT_NE(dst, nullptr);
  EXPECT_TRUE(src->is_signed);
  EXPECT_EQ(dst->value.width, 32u);
  EXPECT_EQ(dst->value.ToUint64(), 0xFFFFFFFFu);
}

TEST(SignedAndUnsigned, ExplicitUnsignedOverrideObservedAtRuntime) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int unsigned src;\n"
      "  longint dst;\n"
      "  initial begin\n"
      "    src = 32'hFFFFFFFF;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* src = f.ctx.FindVariable("src");
  auto* dst = f.ctx.FindVariable("dst");
  ASSERT_NE(src, nullptr);
  ASSERT_NE(dst, nullptr);
  EXPECT_FALSE(src->is_signed);
  EXPECT_EQ(dst->value.width, 64u);
  EXPECT_EQ(dst->value.ToUint64(), 0x00000000FFFFFFFFull);
}

TEST(SignedAndUnsigned, DefaultSignedByteComparesAsSignedOperand) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  byte a;\n"
      "  int result;\n"
      "  initial begin\n"
      "    a = -1;\n"
      "    result = (a < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* a = f.ctx.FindVariable("a");
  auto* result = f.ctx.FindVariable("result");
  ASSERT_NE(a, nullptr);
  ASSERT_NE(result, nullptr);
  EXPECT_TRUE(a->is_signed);
  EXPECT_EQ(result->value.ToUint64(), 1u);
}

TEST(SignedAndUnsigned, DefaultUnsignedVectorComparesAsUnsignedOperand) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit [7:0] b;\n"
      "  int result;\n"
      "  initial begin\n"
      "    b = -1;\n"
      "    result = (b > 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* b = f.ctx.FindVariable("b");
  auto* result = f.ctx.FindVariable("result");
  ASSERT_NE(b, nullptr);
  ASSERT_NE(result, nullptr);
  EXPECT_FALSE(b->is_signed);
  EXPECT_EQ(result->value.ToUint64(), 1u);
}

TEST(SignedAndUnsigned, DefaultSignedIntegerReturnValueSignExtends) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  longint d;\n"
      "  function integer f();\n"
      "    return -1;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    d = f();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* d = f.ctx.FindVariable("d");
  ASSERT_NE(d, nullptr);
  EXPECT_EQ(d->value.width, 64u);
  EXPECT_EQ(d->value.ToUint64(), 0xFFFFFFFFFFFFFFFFull);
}

TEST(SignedAndUnsigned, ForInitIntLoopVariableIsSignedInAProceduralBlock) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  integer count;\n"
      "  initial begin\n"
      "    count = 0;\n"
      "    for (int i = -1; i < 3; i = i + 1) count = count + 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("count")->value.ToUint64(), 4u);
}

TEST(SignedAndUnsigned, ForInitIntLoopVariableIsSignedInAFunctionBody) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  integer count;\n"
      "  function integer steps_from_minus_one;\n"
      "    integer n;\n"
      "    n = 0;\n"
      "    for (int i = -1; i < 3; i = i + 1) n = n + 1;\n"
      "    return n;\n"
      "  endfunction\n"
      "  initial count = steps_from_minus_one();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("count")->value.ToUint64(), 4u);
}

TEST(SignedAndUnsigned, ForInitLogicVectorLoopVariableStaysUnsigned) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  integer count;\n"
      "  initial begin\n"
      "    count = 0;\n"
      "    for (logic [7:0] i = 8'hFF; i > 0; i = i - 1) count = count + 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("count")->value.ToUint64(), 255u);
}

TEST(SignedAndUnsigned, AnInputTakesTheSignOfItsNamedType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef int whole;
typedef logic signed [7:0] octet;
typedef enum int {lo = -5, hi = 5} ends;
typedef struct packed signed {logic [3:0] a, b;} pair;
module c(input var whole a, input var octet b, input var ends e, input var pair p);
  initial #1 $display("%0d %b %0d %b %0d %b %0d %b", a, a < 0, b, b < 0, e, e < 0, p, p < 0);
endmodule
module n(input octet b, input pair p);
  initial #2 $display("%0d %b %0d %b", b, b < 0, p, p < 0);
endmodule
module t;
  whole a = -3;
  octet b = -4;
  ends e = lo;
  pair p = -6;
  c u(a, b, e, p);
  n v(b, p);
endmodule
)",
                       f),
            "-3 1 -4 1 -5 1 -6 1\n-4 1 -6 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SignedAndUnsigned, AnOutputTakesTheSignOfItsNamedType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef int whole;
typedef logic signed [7:0] octet;
typedef enum int {lo = -5, hi = 5} ends;
typedef struct packed signed {logic [3:0] a, b;} pair;
module c(output whole a, output octet b, output ends e, output pair p,
         output wire octet nb, output wire pair np);
  initial begin a = -3; b = -4; e = lo; p = -6; end
  assign nb = -4;
  assign np = -6;
endmodule
module t;
  longint a, b, e, p, nb, np;
  c u(a, b, e, p, nb, np);
  initial #1 $display("%0d %0d %0d %0d %0d %0d", a, b, e, p, nb, np);
endmodule
)",
                       f),
            "-3 -4 -5 -6 -4 -6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SignedAndUnsigned, APortTakesTheSignOfItsTypeParameter) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module c #(type T = logic)(input T i, output T o);
  assign o = i;
  initial #1 $display("%0d %b", i, i < 0);
endmodule
module d #(type T = logic)(input T i, output T o);
  assign o = i;
  initial #2 $display("%0d %b", i, i < 0);
endmodule
module t;
  logic signed [7:0] s = -3;
  logic [7:0] k = 253;
  longint so, ko;
  c #(.T(logic signed [7:0])) u(s, so);
  d #(.T(logic [7:0])) v(k, ko);
  initial #3 $display("%0d", so);
endmodule
)",
                       f),
            "-3 1\n253 0\n-3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
