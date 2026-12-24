#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string Shown(const std::string& args) {
  SimFixture f;
  return RunCapture("module t;\n  initial $write(" + args + ");\nendmodule\n",
                    f);
}

TEST(SizeOfDisplayedData, DecimalPaddedWithLeadingSpaces) {
  EXPECT_EQ(Shown(R"("%3d", 32'd5)"), "  5");
}

TEST(SizeOfDisplayedData, DecimalWiderThanFieldExpands) {
  EXPECT_EQ(Shown(R"("%3d", 32'd1234)"), "1234");
}

TEST(SizeOfDisplayedData, HexPaddedWithLeadingZeros) {
  EXPECT_EQ(Shown(R"("%3h", 32'h5)"), "005");
}

TEST(SizeOfDisplayedData, StringPaddedWithLeadingSpaces) {
  EXPECT_EQ(Shown(R"("%3s", "a")"), "  a");
}

TEST(SizeOfDisplayedData, BinaryPaddedWithLeadingZeros) {
  EXPECT_EQ(Shown(R"("%5b", 4'b101)"), "00101");
}

TEST(SizeOfDisplayedData, ZeroWidthBinaryUsesMinimumWidth) {
  EXPECT_EQ(Shown(R"("%0b", 4'b0010)"), "10");
}

TEST(SizeOfDisplayedData, OctalPaddedWithLeadingZeros) {
  EXPECT_EQ(Shown(R"("%4o", 32'd8)"), "0010");
}

TEST(SizeOfDisplayedData, OctalWidthZeroUsesMinimumWidth) {
  EXPECT_EQ(Shown(R"("%0o", 32'd8)"), "10");
}

TEST(SizeOfDisplayedData, MultiDigitFieldWidthIsParsed) {
  EXPECT_EQ(Shown(R"("%10d", 32'd5)"), "         5");
}

TEST(SizeOfDisplayedData, ValueExactlyFillsField) {
  EXPECT_EQ(Shown(R"("%3d", 32'd100)"), "100");
}

TEST(SizeOfDisplayedData, ZeroValueBinaryUsesMinimumWidth) {
  EXPECT_EQ(Shown(R"("%0b", 4'b0)"), "0");
}

TEST(SizeOfDisplayedData, StringWiderThanFieldExpands) {
  EXPECT_EQ(Shown(R"("%3s", "abcdef")"), "abcdef");
}

TEST(SizeOfDisplayedData, HexWiderThanFieldExpands) {
  EXPECT_EQ(Shown(R"("%3h", 32'h1234)"), "1234");
}

TEST(SizeOfDisplayedData, AutoSizedTwelveBitDecimalAndHexFields) {
  SimFixture f;
  std::string out = RunCapture(
      "module printval;\n"
      "  logic [11:0] r1;\n"
      "  initial begin\n"
      "    r1 = 10;\n"
      "    $display(\":%d: :%h:\", r1, r1);\n"
      "    $display(\":%0d: :%0h:\", r1, r1);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":  10: :00a:\n:10: :a:\n");
}

TEST(SizeOfDisplayedData, AutoSizedDecimalThirtyTwoBitField) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [31:0] v;\n"
      "  initial begin\n"
      "    v = 10;\n"
      "    $display(\":%d:\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":        10:\n");
}

TEST(SizeOfDisplayedData, AutoSizedSixtyFourBitDecimalField) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [63:0] v;\n"
      "  initial begin\n"
      "    v = 10;\n"
      "    $display(\":%d:\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":                  10:\n");
}

TEST(SizeOfDisplayedData, AutoSizedNinetySixBitDecimalRendersEveryWord) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  bit [95:0] d;\n"
      "  initial begin\n"
      "    d = 96'h00000003_00000002_00000001;\n"
      "    $display(\":%d:\", d);\n"
      "    $display(\":%0d:\", d);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            ":         55340232229718589441:\n"
            ":55340232229718589441:\n");
}

TEST(SizeOfDisplayedData, AutoSizedSignedNinetySixBitDecimalField) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  bit signed [95:0] s;\n"
      "  initial begin\n"
      "    s = -1;\n"
      "    $display(\":%d:\", s);\n"
      "    s = -(96'sd1 << 70);\n"
      "    $display(\":%0d:\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            ":                            -1:\n"
            ":-1180591620717411303424:\n");
}

TEST(SizeOfDisplayedData, AutoSizedIntTypeUsesSignedField) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int v;\n"
      "  initial begin\n"
      "    v = 42;\n"
      "    $display(\":%d:\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":         42:\n");
}

TEST(SizeOfDisplayedData, WriteTaskAutoSizesLikeDisplay) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  initial begin\n"
      "    v = 5;\n"
      "    $write(\":%d:\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":  5:");
}

TEST(SizeOfDisplayedData, AutoSizedDecimalSignedCountsSignColumn) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic signed [7:0] v;\n"
      "  initial begin\n"
      "    v = 10;\n"
      "    $display(\":%d:\", v);\n"
      "    v = -5;\n"
      "    $display(\":%d:\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":  10:\n:  -5:\n");
}

TEST(SizeOfDisplayedData, AutoSizedOtherRadicesKeepLeadingZeros) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  initial begin\n"
      "    v = 8'h0a;\n"
      "    $display(\":%h: :%o: :%b:\", v, v, v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":0a: :012: :00001010:\n");
}

TEST(SizeOfDisplayedData, BareArgumentDefaultDecimalIsAutoSized) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  initial begin\n"
      "    a = 42;\n"
      "    $display(a);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, " 42\n");
}

TEST(SizeOfDisplayedData, AutoSizedFieldHoldsUnknownStatusChar) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [11:0] w;\n"
      "  initial $display(\":%d:\", w);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":   x:\n");
}

TEST(SizeOfDisplayedData, AutoSizedDecimalIntegerFunctionReturn) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  function integer add(integer a, integer b);\n"
      "    return a + b;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    $display(\":%d:\", add(10, 20));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":         30:\n");
}

TEST(SizeOfDisplayedData, AutoSizedDecimalNegativeIntegerFunctionReturn) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  function integer neg();\n"
      "    return -5;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    $display(\":%d:\", neg());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":         -5:\n");
}

TEST(SizeOfDisplayedData,
     AutoSizedDecimalUnsignedFunctionReturnKeepsNarrowField) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  function logic [7:0] lo();\n"
      "    return 30;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    $display(\":%d:\", lo());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ": 30:\n");
}

TEST(SizeOfDisplayedData,
     AutoSizedDecimalFunctionReturnMatchesLiteralExpression) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  function integer add(integer a, integer b);\n"
      "    return a + b;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    $display(\":%d::%d:\", add(2, 3), 2 + 3);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":          5::          5:\n");
}

TEST(SizeOfDisplayedData, AutoSizedDecimalIntegerFormalIsSigned) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  function integer half(integer a);\n"
      "    return a / 2;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    $display(\":%d:\", half(-6));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":         -3:\n");
}

TEST(SizeOfDisplayedData, AutoSizedDecimalForInitLoopVariableIsSigned) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    for (int i = -3; i < -2; i = i + 1) $display(\":%d:\", i);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, ":         -3:\n");
}

TEST(SizeOfDisplayedData, ZeroWidthHexAndOctalKeepDigitsAboveBit63) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  initial $display(\"%0h %0o\", 80'h1_0000_0000_0000_00ff,\n"
      "                   80'h1_0000_0000_0000_0000);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "100000000000000ff 2000000000000000000000\n");
}

TEST(SizeOfDisplayedData, ASignedBitHasAColumnForItsSign) {
  EXPECT_EQ(Shown(R"("[%d][%d][%d]", 1'sb1, 1'sb0, 1'b1)"), "[-1][ 0][1]");
}

TEST(SizeOfDisplayedData, ZeroWidthDropsTheZerosBeforeAnUnknownDigit) {
  EXPECT_EQ(Shown(R"("%0h %0x %0o", 16'h00x5, 16'h00z5, 12'o00x7)"),
            "x5 z5 x7");
  EXPECT_EQ(
      Shown(R"("%0h %0h %0o", 16'b0000_01x0, 16'b0000_01z0, 12'b0000_1x0)"),
      "X Z X");
  EXPECT_EQ(Shown(R"("%0h %0o", 16'hx005, 12'oz007)"), "x005 z007");
}

TEST(SizeOfDisplayedData, AWidthBelowTheAutomaticSizeKeepsOnlyTheDigits) {
  EXPECT_EQ(Shown(R"("%2h %2h %3h", 16'h00x5, 16'h0015, 16'h00x5)"),
            "x5 15 0x5");
}

TEST(SizeOfDisplayedData, AnArrayOfByteIsPaddedToTheFieldWidth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  byte a[2] = '{8'h68, 8'h69};\n"
                       "  byte d[] = '{8'h68, 8'h69};\n"
                       "  byte q[$] = {8'h68, 8'h69};\n"
                       "  initial begin\n"
                       "    #1;\n"
                       "    $write(\"[%5s][%1s][%0s][%s]\", a, a, a, a);\n"
                       "    $write(\"[%4s][%1s][%0s]\", d, d, d);\n"
                       "    $write(\"[%3s][%1s][%0s]\", q, q, q);\n"
                       "    $write(\"%s\", $sformatf(\"[%5s]\", a));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "[   hi][hi][hi][hi][  hi][hi][hi][ hi][hi][hi][   hi]");
}

}  // namespace
