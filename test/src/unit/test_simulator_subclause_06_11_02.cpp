#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(TwoStateAndFourState, UnsignedWideningZeroExtends) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [3:0] src;\n"
      "  bit [7:0] dst;\n"
      "  initial begin\n"
      "    src = 4'hA;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 8u);
  EXPECT_EQ(var->value.ToUint64(), 0x0Au);
}

TEST(TwoStateAndFourState, SignedWideningSignExtends) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  byte src;\n"
      "  int dst;\n"
      "  initial begin\n"
      "    src = -2;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 32u);
  EXPECT_EQ(var->value.ToUint64(), 0xFFFFFFFEu);
}

TEST(TwoStateAndFourState, NarrowingTruncatesMSBs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [7:0] src;\n"
      "  bit [3:0] dst;\n"
      "  initial begin\n"
      "    src = 8'hAB;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 4u);
  EXPECT_EQ(var->value.ToUint64(), 0xBu);
}

TEST(TwoStateAndFourState, FourToTwoStateZeroesOnlyXzBits) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  bit [7:0] dst;\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0xA4u);
}

TEST(TwoStateAndFourState, FourStateVariableHoldsXAndZ) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a;\n"
      "  initial a = 4'b1x0z;\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToString(), "1x0z");
}

TEST(TwoStateAndFourState, IntegerKeepsXzThatIntZeroes) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  int two_state;\n"
      "  integer four_state;\n"
      "  initial begin\n"
      "    src = 8'bxxxxxxxx;\n"
      "    two_state = src;\n"
      "    four_state = src;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* two = f.ctx.FindVariable("two_state");
  auto* four = f.ctx.FindVariable("four_state");
  ASSERT_NE(two, nullptr);
  ASSERT_NE(four, nullptr);
  EXPECT_TRUE(two->value.IsKnown());
  EXPECT_EQ(two->value.ToUint64(), 0u);
  EXPECT_FALSE(four->value.IsKnown());
}

TEST(TwoStateAndFourState, PositiveSignedWideningFillsZero) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  byte src;\n"
      "  int dst;\n"
      "  initial begin\n"
      "    src = 8'sd5;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 32u);
  EXPECT_EQ(var->value.ToUint64(), 0x00000005u);
}

TEST(TwoStateAndFourState, LogicAndRegSimulateIdentically) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  reg [7:0] b;\n"
      "  initial begin\n"
      "    a = 8'hCA;\n"
      "    b = 8'hCA;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), vb->value.ToUint64());
  EXPECT_EQ(va->value.width, vb->value.width);
}

TEST(TwoStateAndFourState, MultiWordSignedWideningSignExtends) {
  SimFixture f;
  auto* dst = RunAndFindVar(
      "module t;\n"
      "  bit signed [31:0]  src;\n"
      "  bit signed [127:0] dst;\n"
      "  initial begin\n"
      "    src = 32'sh80000000;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(dst, nullptr);
  EXPECT_EQ(dst->value.width, 128u);
  ASSERT_EQ(dst->value.nwords, 2u);

  EXPECT_EQ(dst->value.words[0].aval, 0xFFFFFFFF80000000ull);
  EXPECT_EQ(dst->value.words[1].aval, 0xFFFFFFFFFFFFFFFFull);
}

TEST(TwoStateAndFourState, MultiWordNarrowingTruncatesMSBs) {
  SimFixture f;
  auto* dst = RunAndFindVar(
      "module t;\n"
      "  bit [127:0] src;\n"
      "  bit [31:0]  dst;\n"
      "  initial begin\n"
      "    src = 128'hAAAAAAAA_BBBBBBBB_CCCCCCCC_DDDDDDDD;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(dst, nullptr);
  EXPECT_EQ(dst->value.width, 32u);
  EXPECT_EQ(dst->value.ToUint64(), 0xDDDDDDDDu);
}

TEST(TwoStateAndFourState, MultiWordFourToTwoStateZeroesXz) {
  SimFixture f;
  auto* dst = RunAndFindVar(
      "module t;\n"
      "  logic [127:0] src;\n"
      "  bit   [127:0] dst;\n"
      "  initial begin\n"
      "    src = {64'hxxxxxxxxxxxxxxxx, 64'hCAFEBABEDEADBEEF};\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(dst, nullptr);
  EXPECT_EQ(dst->value.width, 128u);
  ASSERT_EQ(dst->value.nwords, 2u);
  EXPECT_TRUE(dst->value.IsKnown());
  EXPECT_EQ(dst->value.words[0].aval, 0xCAFEBABEDEADBEEFull);
  EXPECT_EQ(dst->value.words[1].aval, 0ull);
}

TEST(TwoStateAndFourState, TwoStateInitializerZeroesXz) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit [7:0] a = 8'b1010_x10z;\n"
      "  bit       b = 1'bx;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_TRUE(va->value.IsKnown());
  EXPECT_EQ(va->value.ToUint64(), 0xA4u);
  EXPECT_TRUE(vb->value.IsKnown());
  EXPECT_EQ(vb->value.ToUint64(), 0u);
}

TEST(TwoStateAndFourState, FourStateInitializerKeepsXz) {
  SimFixture f;
  auto* va = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a = 8'b1010_x10z;\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(va, nullptr);
  EXPECT_FALSE(va->value.IsKnown());
  EXPECT_EQ(va->value.ToString(), "1010x10z");
}

TEST(TwoStateAndFourState, RegHoldsXAndZ) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  reg [3:0] a;\n"
      "  initial a = 4'b1x0z;\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToString(), "1x0z");
}

TEST(TwoStateAndFourState, TimeHoldsXAndZ) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  time ts;\n"
      "  initial ts = 64'b1x0z;\n"
      "endmodule\n",
      f, "ts");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 64u);
  EXPECT_FALSE(var->value.IsKnown());
}

TEST(TwoStateAndFourState, ByteConversionZeroesXz) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  byte dst;\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0xA4u);
}

TEST(TwoStateAndFourState, ShortintConversionZeroesXz) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] src;\n"
      "  shortint dst;\n"
      "  initial begin\n"
      "    src = 16'b0000_0000_1010_x10z;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0x00A4u);
}

TEST(TwoStateAndFourState, LongintConversionZeroesXz) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [63:0] src;\n"
      "  longint dst;\n"
      "  initial begin\n"
      "    src = 64'b1010_x10z;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0xA4u);
}

TEST(TwoStateAndFourState, UnsignedByteWideningZeroExtends) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  byte unsigned src;\n"
      "  int dst;\n"
      "  initial begin\n"
      "    src = 8'hFF;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 32u);
  EXPECT_EQ(var->value.ToUint64(), 0x000000FFu);
}

TEST(TwoStateAndFourState, FunctionBodyZeroesXzIntoATwoStateTarget) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  bit [7:0] dst;\n"
      "  function void copy();\n"
      "    dst = src;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    copy();\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0xA4u);
}

TEST(TwoStateAndFourState, FunctionBodyTwoStateLocalZeroesXz) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  logic [7:0] dst;\n"
      "  function void copy();\n"
      "    bit [7:0] tmp;\n"
      "    tmp = src;\n"
      "    dst = tmp;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    copy();\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0xA4u);
}

TEST(TwoStateAndFourState, FunctionBodyFourStateLocalKeepsXz) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  logic [7:0] dst;\n"
      "  function void copy();\n"
      "    logic [7:0] tmp;\n"
      "    tmp = src;\n"
      "    dst = tmp;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    copy();\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToString(), "1010x10z");
}

TEST(TwoStateAndFourState, FunctionBodyLocalOfATypedefNameKeepsXz) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef logic [7:0] octet;\n"
      "  logic [7:0] src;\n"
      "  logic [7:0] dst;\n"
      "  function void copy();\n"
      "    octet tmp;\n"
      "    tmp = src;\n"
      "    dst = tmp;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    copy();\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToString(), "1010x10z");
}

TEST(TwoStateAndFourState, TwoStateFormalZeroesXzAtTheCall) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  logic [7:0] dst;\n"
      "  function void take(input bit [7:0] p);\n"
      "    dst = p;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    take(src);\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0xA4u);
}

TEST(TwoStateAndFourState, FourStateFormalKeepsXzAtTheCall) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  logic [7:0] dst;\n"
      "  function void take(input logic [7:0] p);\n"
      "    dst = p;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    take(src);\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToString(), "1010x10z");
}

TEST(TwoStateAndFourState, TwoStateFunctionReturnZeroesXz) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  logic [7:0] dst;\n"
      "  function bit [7:0] pass();\n"
      "    return src;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    dst = pass();\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0xA4u);
}

TEST(TwoStateAndFourState, TwoStateFunctionNameAssignZeroesXz) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] src;\n"
      "  logic [7:0] dst;\n"
      "  function bit [7:0] pass();\n"
      "    pass = src;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    src = 8'b1010_x10z;\n"
      "    dst = pass();\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0xA4u);
}

TEST(TwoStateAndFourState, TwoStateUnpackedElementZeroesXzAtEitherRank) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit [7:0] c [0:1];\n"
      "  bit [7:0] d [0:1][0:1];\n"
      "  initial begin\n"
      "    c[0] = 8'hxx;\n"
      "    d[0][0] = 8'hxx;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* vc = f.ctx.FindVariable("c[0]");
  auto* vd = f.ctx.FindVariable("d[0][0]");
  ASSERT_NE(vc, nullptr);
  ASSERT_NE(vd, nullptr);
  EXPECT_EQ(vc->value.ToString(), "00000000");
  EXPECT_EQ(vd->value.ToString(), vc->value.ToString());
}

TEST(TwoStateAndFourState, TwoStateUnpackedElementZeroesHighImpedance) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [7:0] c [0:1];\n"
      "  initial c[1] = 8'hzz;\n"
      "endmodule\n",
      f, "c[1]");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.words[0].aval & 0xFFU, 0u);
  EXPECT_EQ(var->value.words[0].bval & 0xFFU, 0u);
}

TEST(TwoStateAndFourState, FourStateUnpackedElementKeepsXz) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] e [0:1];\n"
      "  initial e[0] = 8'b1010_x10z;\n"
      "endmodule\n",
      f, "e[0]");
  ASSERT_NE(var, nullptr);
  EXPECT_FALSE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToString(), "1010x10z");
}

TEST(TwoStateAndFourState, TwoStateBodyLocalDropsItsInitializersUnknownBits) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] seed;\n"
      "  int result;\n"
      "  function automatic void probe();\n"
      "    int v = seed;\n"
      "    result = $isunknown(v);\n"
      "  endfunction\n"
      "  initial begin\n"
      "    seed = 8'b1x0z0000;\n"
      "    probe();\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(TwoStateAndFourState, TwoStateBodyLocalAssignedAfterDeclarationDropsThem) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] seed;\n"
      "  int result;\n"
      "  function void probe();\n"
      "    int v;\n"
      "    v = seed;\n"
      "    result = $isunknown(v);\n"
      "  endfunction\n"
      "  initial begin\n"
      "    seed = 8'b1x0z0000;\n"
      "    probe();\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(TwoStateAndFourState, TwoStateBodyLocalKeepsTheKnownBitsOfItsInitializer) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] seed;\n"
      "  int result;\n"
      "  function automatic void probe();\n"
      "    int v = seed;\n"
      "    result = v;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    seed = 8'b1010_x10z;\n"
      "    probe();\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xA4u);
}

TEST(TwoStateAndFourState, TwoStateArrayPositionalInitDropsUnknownBits) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [7:0] c [0:1] = '{8'hxx, 8'h00};\n"
      "endmodule\n",
      f, "c[0]");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "00000000");
}

TEST(TwoStateAndFourState, TwoStateArrayReplicatedInitDropsUnknownBits) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [7:0] c [0:1] = '{2{8'hxx}};\n"
      "endmodule\n",
      f, "c[0]");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "00000000");
}

TEST(TwoStateAndFourState, TwoStateArrayDefaultKeyedInitDropsUnknownBits) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [7:0] c [0:1] = '{default: 8'hxx};\n"
      "endmodule\n",
      f, "c[0]");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "00000000");
}

TEST(TwoStateAndFourState, FourStateArrayPositionalInitKeepsUnknownBits) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] d [0:1] = '{8'hxx, 8'h00};\n"
      "endmodule\n",
      f, "d[0]");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "xxxxxxxx");
}

TEST(TwoStateAndFourState, TwoStateArrayInitLeavesItsSourceVariableAlone) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] s = 8'hxx;\n"
      "  bit [7:0] c [0:1] = '{s, 8'h00};\n"
      "endmodule\n",
      f, "s");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "xxxxxxxx");
}

TEST(TwoStateAndFourState, NegativeInitializerFillsALongintAndATime) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  longint lo = -1, lo2; time t = -1; longint neg;\n"
                 "  int i = -5;\n"
                 "  initial begin\n"
                 "    lo2 = i;\n"
                 "    neg = -(64'd1 << 32);\n"
                 "    $display(\"lo=%0d lo2=%0d t=%0d neg=%0d\", lo, lo2, "
                 "t, neg);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "lo=-1 lo2=-5 t=18446744073709551615 neg=-4294967296\n");
}

TEST(TwoStateAndFourState, SignednessDefaultsDecideTheReadOfAnInitializer) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  byte by = 200; shortint sh = 16'hFFFF;\n"
                 "  int i = 32'hFFFFFFFF; longint lo = -1; integer in = -1;\n"
                 "  bit [7:0] b = -1; logic [7:0] l = -1;\n"
                 "  int unsigned ui = -1; time t = -1;\n"
                 "  int signed si = -1; bit signed [7:0] sb = 8'hFF;\n"
                 "  logic unsigned [31:0] ul = -1;\n"
                 "  initial begin\n"
                 "    $display(\"by=%0d sh=%0d i=%0d lo=%0d in=%0d\", by, sh, "
                 "i, lo, in);\n"
                 "    $display(\"b=%0d l=%0d ui=%0d t=%0d\", b, l, ui, t);\n"
                 "    $display(\"si=%0d sb=%0d ul=%0d\", si, sb, ul);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "by=-56 sh=-1 i=-1 lo=-1 in=-1\n"
      "b=255 l=255 ui=4294967295 t=18446744073709551615\n"
      "si=-1 sb=-1 ul=4294967295\n");
}

TEST(TwoStateAndFourState, ConversionsIntoAClassAStructAndAPackage) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package k;\n"
                 "  int ps; int pu; byte pt;\n"
                 "endpackage\n"
                 "class C;\n"
                 "  int cs; int cu; byte ct;\n"
                 "endclass\n"
                 "module t;\n"
                 "  typedef struct { int ss; int su; byte st; } S;\n"
                 "  S s; S a [2];\n"
                 "  C c = new;\n"
                 "  byte n = -3;\n"
                 "  bit [7:0] u = 8'hFD;\n"
                 "  logic [11:0] w = 12'h3x5;\n"
                 "  initial begin\n"
                 "    k::ps = n; k::pu = u; k::pt = w;\n"
                 "    c.cs = n; c.cu = u; c.ct = w;\n"
                 "    a[1].ss = n; a[1].su = u; a[1].st = w;\n"
                 "    s.su = u; s.st = w;\n"
                 "    $display(\"%0d %0d %h\", k::ps, k::pu, k::pt);\n"
                 "    $display(\"%0d %0d %h\", c.cs, c.cu, c.ct);\n"
                 "    $display(\"%0d %0d %h\", a[1].ss, a[1].su, a[1].st);\n"
                 "    $display(\"%0d %h\", s.su, s.st);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "-3 253 05\n-3 253 05\n-3 253 05\n253 05\n");
}

TEST(TwoStateAndFourState, SignedValueWidenedIntoAMemberSignExtends) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef struct { int ss; } S;\n"
                       "typedef struct packed { int ps; } P;\n"
                       "typedef union packed { int a; bit [31:0] b; } U;\n"
                       "class C; S s; endclass\n"
                       "package k; S ks; endpackage\n"
                       "module t;\n"
                       "  byte n = -3;\n"
                       "  wire signed [7:0] nw = -3;\n"
                       "  S s1, s2, s3, s4, s5, s6; P p; U u; C c = new;\n"
                       "  S s7 = '{ss: 8'sd253};\n"
                       "  assign s6.ss = nw;\n"
                       "  initial begin\n"
                       "    s1.ss = n; p.ps = n; u.a = n; c.s.ss = n;\n"
                       "    k::ks.ss = n; s2.ss <= n; s3 = '{ss: n};\n"
                       "    s4 = '{n}; s5.ss = 8'sd253;\n"
                       "    #1 $display(\"%0d %0d %0d %0d %0d %0d\", s1.ss, "
                       "p.ps, u.a, c.s.ss,\n"
                       "                k::ks.ss, s2.ss);\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", s3.ss, s4.ss, "
                       "s5.ss, s6.ss, s7.ss);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "-3 -3 -3 -3 -3 -3\n-3 -3 -3 -3 -3\n");
}

TEST(TwoStateAndFourState, LogicAndRegDenoteTheSameType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  task automatic tk(ref logic [3:0] a);\n"
                 "    a = 4'h5;\n"
                 "  endtask\n"
                 "  reg [3:0] r;\n"
                 "  initial begin\n"
                 "    tk(r);\n"
                 "    $display(\"%0d %0d %0d %h\", type(logic [3:0]) == "
                 "type(reg [3:0]),\n"
                 "             type(reg) == type(logic),\n"
                 "             type(bit [3:0]) == type(logic [3:0]), r);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1 0 5\n");
}

TEST(TwoStateAndFourState, TwoStateQueueElementZeroesXzHoweverItIsStored) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  logic [7:0] src = 8'b1x0z_0101;\n"
          "  bit [7:0] q [$];\n"
          "  bit [7:0] i [$] = {8'b1x0z_0101, 4'b1x0z};\n"
          "  initial begin\n"
          "    q.push_back(src); q.push_front(4'b1x0z); q.insert(1, 4'bzz11);\n"
          "    $display(\"%b %b %b\", q[0], q[1], q[2]);\n"
          "    q = {src, 4'bx100};\n"
          "    $display(\"%b %b\", q[0], q[1]);\n"
          "    q = '{4'b01zx, src};\n"
          "    $display(\"%b %b\", q[0], q[1]);\n"
          "    q[0] = 4'bzz11; q[$+1] = 4'b1x0z;\n"
          "    $display(\"%b %b %b\", q[0], q[1], q[2]);\n"
          "    $display(\"%b %b %b\", i[0], i[1], src);\n"
          "  end\n"
          "endmodule\n",
          f),
      "00001000 00000011 10000101\n"
      "10000101 00000100\n"
      "00000100 10000101\n"
      "00000011 10000101 00001000\n"
      "10000101 00001000 1x0z0101\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TwoStateAndFourState, TwoStateDynamicArrayElementZeroesXz) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef bit [7:0] b2_t [2];\n"
                       "  bit [7:0] d [] = '{8'bx1, 8'hzF};\n"
                       "  bit [7:0] e [];\n"
                       "  initial begin\n"
                       "    e = new[3](b2_t'{8'bx1, 8'hzF});\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", d[0], d[1], "
                       "e[0], e[1], e[2]);\n"
                       "    e[2] = 8'b1x0z_0101;\n"
                       "    $display(\"%0d\", e[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 15 1 15 0\n"
            "133\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TwoStateAndFourState, TwoStateQueueElementZeroesXzWhereverTheQueueIs) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p; bit [3:0] pq [$]; endpackage\n"
                 "module t;\n"
                 "  class C; bit [3:0] cq [$]; endclass\n"
                 "  typedef struct { bit [3:0] m [$]; } S;\n"
                 "  C c = new;\n"
                 "  S s;\n"
                 "  bit [3:0] aq [2][$];\n"
                 "  function automatic void show(bit [3:0] fq [$]);\n"
                 "    fq.push_back(4'bz1x1);\n"
                 "    $display(\"%b %b\", fq[0], fq[1]);\n"
                 "  endfunction\n"
                 "  initial begin\n"
                 "    automatic bit [3:0] lq [$];\n"
                 "    p::pq.push_back(4'b1x0z); c.cq.push_back(4'b1x0z);\n"
                 "    s.m.push_back(4'b1x0z); aq[1].push_back(4'b1x0z);\n"
                 "    lq.push_back(4'b1x0z);\n"
                 "    $display(\"%b %b %b %b %b\", p::pq[0], c.cq[0], s.m[0], "
                 "aq[1][0], lq[0]);\n"
                 "    show(lq);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1000 1000 1000 1000 1000\n"
      "1000 0101\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TwoStateAndFourState, TheElementTypeDecidesWhetherAQueueKeepsXz) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef bit [3:0] n_t;\n"
          "  typedef logic [3:0] l_t;\n"
          "  typedef struct packed { bit [1:0] a; bit [1:0] b; } two_t;\n"
          "  typedef struct packed { bit [1:0] a; logic [1:0] b; } four_t;\n"
          "  typedef enum logic [3:0] { E0, E1 } e_t;\n"
          "  n_t nq [$]; two_t tq [$];\n"
          "  l_t lq [$]; four_t fq [$]; integer iq [$]; e_t eq [$];\n"
          "  initial begin\n"
          "    nq.push_back(4'b1x0z); tq.push_back(4'b1x0z);\n"
          "    lq.push_back(4'b1x0z); fq.push_back(4'b1x0z); "
          "iq.push_back(4'b1x0z);\n"
          "    eq.push_back(e_t'(4'b1x0z));\n"
          "    $display(\"%b %b\", nq[0], tq[0]);\n"
          "    $display(\"%b %b %b %b\", lq[0], fq[0], iq[0], eq[0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1000 1000\n"
      "1x0z 1x0z 00000000000000000000000000001x0z 1x0z\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TwoStateAndFourState, IntByteAndEnumElementsZeroXz) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef enum bit [3:0] { B0, B8 = 4'd8 } eb_t;\n"
          "  int iq [$]; int id [];\n"
          "  byte bq [$]; byte bd [] = '{8'b1x0z_0101};\n"
          "  eb_t eq [$]; eb_t ed [];\n"
          "  initial begin\n"
          "    iq.push_back(4'b1x0z); iq[$+1] = 8'b1x0z_0101;\n"
          "    bq = {8'b1x0z_0101, 4'bz111};\n"
          "    id = new[2]; id[1] = 4'b1x0z;\n"
          "    eq.push_back(eb_t'(4'b1x0z));\n"
          "    ed = new[1]; ed[0] = eb_t'(4'b1x0z);\n"
          "    $display(\"%0d %0d %0d %0d\", iq[0], iq[1], bq[0], bq[1]);\n"
          "    $display(\"%0d %0d %0d\", id[0], id[1], bd[0]);\n"
          "    $display(\"%b %b\", eq[0], ed[0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "8 133 -123 7\n"
      "0 8 -123\n"
      "1000 1000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TwoStateAndFourState, FourStateDynamicArrayElementKeepsXz) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef logic [3:0] l_t;\n"
          "  typedef struct packed { bit [1:0] a; logic [1:0] b; } four_t;\n"
          "  typedef enum logic [3:0] { E0, E1 } e_t;\n"
          "  logic [3:0] d [] = '{4'b1x0z};\n"
          "  l_t l []; integer i []; four_t s []; e_t e [];\n"
          "  initial begin\n"
          "    l = new[1]; i = new[1]; s = new[1]; e = new[1];\n"
          "    l[0] = 4'b1x0z; i[0] = 4'b1x0z; s[0] = 4'b1x0z;\n"
          "    e[0] = e_t'(4'b1x0z);\n"
          "    $display(\"%b %b %b %b\", d[0], l[0], s[0], e[0]);\n"
          "    $display(\"%b\", i[0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1x0z 1x0z 1x0z 1x0z\n"
      "00000000000000000000000000001x0z\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TwoStateAndFourState, NamedAndPackedTwoStateDynamicArrayElementsZeroXz) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  typedef bit [3:0] n_t;\n"
                "  typedef struct packed { bit [1:0] a; bit [1:0] b; } two_t;\n"
                "  n_t n [] = '{4'b1x0z};\n"
                "  two_t s [];\n"
                "  initial begin\n"
                "    n = new[2](n); n[1] = 4'bz1x1;\n"
                "    s = new[2]; s[0] = 4'b1x0z;\n"
                "    $display(\"%b %b %b %b\", n[0], n[1], s[0], s[1]);\n"
                "  end\n"
                "endmodule\n",
                f),
            "1000 0101 1000 0000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
