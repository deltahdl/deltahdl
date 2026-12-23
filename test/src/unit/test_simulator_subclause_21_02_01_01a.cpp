#include <gtest/gtest.h>

#include <iostream>
#include <sstream>
#include <streambuf>
#include <string>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_captured_output.h"
#include "helpers_reported_error.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

std::string CaptureDisplayOutput(const std::string& src, SimFixture& f) {
  std::ostringstream captured;
  std::streambuf* old_buf = std::cout.rdbuf(captured.rdbuf());
  auto* design = ElaborateSrc(src, f);
  if (design != nullptr) LowerAndRun(design, f);
  std::cout.rdbuf(old_buf);
  return captured.str();
}

std::string Shown(const std::string& args) {
  SimFixture f;
  return RunCapture("module t;\n  initial $write(" + args + ");\nendmodule\n",
                    f);
}

TEST(SubroutineCallExprSim, SystemTaskDisplay) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd10;\n"
      "    $display(\"x=%0d\", x);\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(SysTask, FormatOctal) {
  EXPECT_EQ(Shown(R"("%o", 32'd8)"), "00000000010");
}

TEST(SysTask, RealFormatExponential) {
  EXPECT_EQ(Shown(R"("%e", 1.5)"), "1.500000e+00");
}

TEST(SysTask, RealFormatDecimal) {
  EXPECT_EQ(Shown(R"("%f", 2.5)"), "2.500000");
}

TEST(DisplayFormat, RealSpecifierDecodesA32BitVectorAsSinglePrecision) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  shortreal r;\n"
                       "  initial begin\n"
                       "    r = 1.5;\n"
                       "    $write(\"%f\", r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1.500000");
}

TEST(FormatArg, DecimalUnsigned) {
  Arena arena;
  auto val = MakeLogic4VecVal(arena, 8, 42);
  EXPECT_EQ(FormatArg(val, 'd'), "42");
}

TEST(FormatArg, CharacterUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%C%c", 8'h5A, 8'h5A)"), "ZZ");
}

TEST(FormatArg, HexUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%H %h", 16'hCAFE, 16'hCAFE)"), "cafe cafe");
}

TEST(FormatArg, HexAlternateUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%X %x", 16'hBEEF, 16'hBEEF)"), "beef beef");
}

TEST(FormatArg, DecimalUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%D %d", 16'd1234, 16'd1234)"), " 1234  1234");
}

TEST(FormatArg, OctalUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%O %o", 16'o123, 16'o123)"), "000123 000123");
}

TEST(FormatArg, BinaryUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%B %b", 8'b10110100, 8'b10110100)"), "10110100 10110100");
}

TEST(FormatArg, RealExponentialUppercaseWritesAnUppercaseExponentLetter) {
  EXPECT_EQ(Shown(R"("%e %E", 7.25, 7.25)"), "7.250000e+00 7.250000E+00");
}

TEST(FormatArg, RealDecimalUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%F %f", 3.5, 3.5)"), "3.500000 3.500000");
}

TEST(FormatArg, RealGeneralUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%G %g", 12.5, 12.5)"), "12.5 12.5");
}

TEST(SysTask, FormatCharacterInString) {
  EXPECT_EQ(Shown(R"("%c", 8'h42)"), "B");
}

TEST(SysTask, RealFormatGeneral) { EXPECT_EQ(Shown(R"("%g", 4.25)"), "4.25"); }

TEST(SysTask, FormatLibrarySubstitutesWithoutArgument) {
  EXPECT_EQ(Shown(R"("%l %0d", 5)"), "work.t 5");
}

TEST(SysTask, FormatLibraryRendersDotSeparatedBinding) {
  EXPECT_EQ(Shown(R"("[%l]")"), "[work.t]");
}

TEST(SysTask, FormatLibraryUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%L %l")"), "work.t work.t");
}

TEST(SysTask, FormatTimeUsesTimeformatSpec) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  initial begin\n"
                       "    $timeformat(-9, 2, \" ns\", 1);\n"
                       "    $write(\"%t\", 42);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "42.00 ns");
}

TEST(SysTask, FormatTimeUppercaseUsesTimeformatSpec) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  initial begin\n"
                       "    $timeformat(-9, 1, \" ps\", 1);\n"
                       "    $write(\"%T|%t\", 7, 7);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7.0 ps|7.0 ps");
}

TEST(SysTask, BareExpressionInDisplayBRendersAsBinary) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  integer v;\n"
      "  initial begin\n"
      "    v = 5;\n"
      "    $displayb(v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("101"), std::string::npos);
}

TEST(SysTask, BareExpressionInDisplayHRendersAsHex) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  reg [15:0] v;\n"
      "  initial begin\n"
      "    v = 16'hcafe;\n"
      "    $displayh(v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("cafe"), std::string::npos);
}

TEST(SysTask, BareExpressionInDisplayORendersAsOctal) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  integer v;\n"
      "  initial begin\n"
      "    v = 8;\n"
      "    $displayo(v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("10"), std::string::npos);
}

TEST(SysTask, BareExpressionInDisplayRendersAsDecimal) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  integer v;\n"
      "  initial begin\n"
      "    v = 42;\n"
      "    $display(v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("42"), std::string::npos);
}

TEST(SysTask, BareStringExpressionRendersAsCharacterSequence) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    s = \"hello\";\n"
      "    $display(s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("hello"), std::string::npos);
}

TEST(FormatArg, UnformattedTwoValueEmitsLittleEndianWord) {
  Arena arena;
  auto val = MakeLogic4VecVal(arena, 8, 0xA5);
  auto out = FormatArg(val, 'u');
  ASSERT_EQ(out.size(), 4u);
  EXPECT_EQ(static_cast<unsigned char>(out[0]), 0xA5u);
  EXPECT_EQ(static_cast<unsigned char>(out[1]), 0x00u);
  EXPECT_EQ(static_cast<unsigned char>(out[2]), 0x00u);
  EXPECT_EQ(static_cast<unsigned char>(out[3]), 0x00u);
}

TEST(FormatArg, UnformattedTwoValueTreatsXZAsZero) {
  Arena arena;
  auto val = MakeLogic4Vec(arena, 4);
  val.words[0].aval = 0x6;
  val.words[0].bval = 0x3;
  auto out = FormatArg(val, 'u');
  ASSERT_EQ(out.size(), 4u);
  EXPECT_EQ(static_cast<unsigned char>(out[0]), 0x4u);
}

TEST(FormatArg, UnformattedFourValuePreservesXZ) {
  Arena arena;
  auto val = MakeLogic4Vec(arena, 4);
  val.words[0].aval = 0x6;
  val.words[0].bval = 0x3;
  auto out = FormatArg(val, 'z');
  ASSERT_EQ(out.size(), 8u);
  EXPECT_EQ(static_cast<unsigned char>(out[0]), 0x6u);
  EXPECT_EQ(static_cast<unsigned char>(out[4]), 0x3u);
  EXPECT_NE(FormatArg(val, 'z'), FormatArg(val, 'u'));
}

TEST(FormatArg, UnformattedUppercaseMatchesLowercase) {
  EXPECT_EQ(Shown(R"("%U", 16'hBEEF)"), std::string("\xEF\xBE\0\0", 4));
  EXPECT_EQ(Shown(R"("%Z", 16'hBEEF)"), std::string("\xEF\xBE\0\0\0\0\0\0", 8));
}

TEST(FormatArg, UnformattedDataFillsAUnitForEvery32Bits) {
  EXPECT_EQ(Shown(R"("%u", 40'h12_3456_789A)"),
            std::string("\x9A\x78\x56\x34\x12\0\0\0", 8));
  EXPECT_EQ(Shown(R"("%z", 40'hx2_3456_789A)"),
            std::string("\x9A\x78\x56\x34\0\0\0\0"
                        "\xF2\0\0\0\xF0\0\0\0",
                        16));
}

TEST(SysTask, UnformattedTwoValueZeroesXZFromSource) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  logic [3:0] r;\n"
      "  initial begin\n"
      "    r = 4'b01xz;\n"
      "    $write(\"%u\", r);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_EQ(out.size(), 4u);
  EXPECT_EQ(static_cast<unsigned char>(out[0]), 0x4u);
  EXPECT_EQ(static_cast<unsigned char>(out[1]), 0x0u);
}

TEST(SysTask, RealFormatWidthAndPrecisionG) {
  EXPECT_EQ(Shown(R"("%10.3g", 3.14159)"), "      3.14");
}

TEST(SysTask, RealFormatPrecisionOnlyF) {
  EXPECT_EQ(Shown(R"("%.3f", 3.14159)"), "3.142");
}

TEST(SysTask, RealFormatPrecisionFromSource) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  real r;\n"
      "  initial begin\n"
      "    r = 3.14159;\n"
      "    $display(\"%.2f\", r);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("3.14"), std::string::npos);
}

TEST(SysTask, RealFormatTakesCFlags) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  real x = 3.14159, n = -2.5;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $display(\"[%-10.3f][%+e][%#.0f][% f][%010.3f][%08.2f]\",\n"
      "             x, x, x, x, x, n);\n"
      "    s = $sformatf(\"[%-8.2f][%+.1f][% .1f]\", n, n, x);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "[3.142     ][+3.141590e+00][3.][ 3.141590][000003.142][-0002.50]\n"
            "[-2.50   ][-2.5][ 3.1]\n");
}

TEST(SysTask, RealFormatFlagsStandInAnyOrder) {
  EXPECT_EQ(Shown(R"("[%0+8.2f][%+08.2f]", 3.14159, 3.14159)"),
            "[+0003.14][+0003.14]");
  EXPECT_EQ(Shown(R"("[%0 8.2f][% 08.2f]", 3.14159, 3.14159)"),
            "[ 0003.14][ 0003.14]");
  EXPECT_EQ(Shown(R"("[%0-8.2f][%-08.2f]", 3.14159, 3.14159)"),
            "[3.14    ][3.14    ]");
  EXPECT_EQ(Shown(R"("[%#.0e][%#g][%#.3G]", 3.14159, 1.5, 1.0e10)"),
            "[3.e+00][1.50000][1.00E+10]");
}

TEST(SysTask, ARealSpecifierShowsAnIntegralArgumentByItsValue) {
  EXPECT_EQ(
      Shown(R"("%.1f %.1e %g", -8'sd3, 72'h1_0000_0000_0000_0000, 8'd200)"),
      "-3.0 1.8e+19 200");
}

TEST(SysTask, ALongRealIsPrintedWhole) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string s;\n"
                       "  initial begin\n"
                       "    s = $sformatf(\"%.300f\", 1e300);\n"
                       "    $write(\"%0d %s\", s.len(), s.substr(299, 303));\n"
                       "    $swrite(s, \"%.300f\", -1e300);\n"
                       "    $write(\" %0d\", s.len());\n"
                       "    $sformat(s, \"%+.300f\", 1e300);\n"
                       "    $write(\" %0d\", s.len());\n"
                       "    s = $sformatf(\"%.600e\", 1e300);\n"
                       "    $write(\" %0d %s\", s.len(), s.substr(602, 606));\n"
                       "    s = $sformatf(\"%#.600g\", 1e300);\n"
                       "    $write(\" %0d\", s.len());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "602 60.00 603 603 607 e+300 601");
}

TEST(SysTask, ALongRealIsWrittenWholeToAFile) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial $fdisplay(1, \"%.300f\", 1e300);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout().size(), 603u);
}

TEST(SysTask, UppercaseRealSpecifiersWriteUppercaseLetters) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  shortreal sr = 2.5;\n"
      "  real r = 3.14159265, big = 1.0e10;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $display(\"%E %e\", sr, sr);\n"
      "    $display(\"[%G][%10.2E][%F]\", big, r, r);\n"
      "    s = $sformatf(\"%E\", r);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "2.500000E+00 2.500000e+00\n"
            "[1E+10][  3.14E+00][3.141593]\n"
            "3.141593E+00\n");
}

TEST(SysTask, LeadingZeroWidthOnDecimalIsNoZeroFlag) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  initial $display(\"[%05d][%5d]\", 7, 7);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "[    7][    7]\n");
}

TEST(SysTask, EachSpecifierConsumesFollowingArgumentInOrder) {
  EXPECT_EQ(Shown(R"("%0d %0d", 8'd3, 8'd7)"), "3 7");
}

TEST(SysTask, BareExpressionInWriteHRendersAsHex) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  reg [15:0] v;\n"
      "  initial begin\n"
      "    v = 16'hbeef;\n"
      "    $writeh(v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("beef"), std::string::npos);
  EXPECT_EQ(out.find('\n'), std::string::npos);
}

TEST(SysTask, IntegerSpecifierRendersEnumValue) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  typedef enum logic [1:0] {RED, GREEN, BLUE} color_t;\n"
      "  color_t c;\n"
      "  initial begin\n"
      "    c = BLUE;\n"
      "    $display(\"%0d\", c);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find('2'), std::string::npos);
}

TEST(SysTask, IntegerSpecifierRendersPackedStruct) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
      "  ab_t s;\n"
      "  initial begin\n"
      "    s.a = 8'hAA;\n"
      "    s.b = 8'hBB;\n"
      "    $display(\"%h\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("aabb"), std::string::npos);
}

TEST(SysTask, IntegerSpecifierRendersTypedefIntegral) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  typedef logic [7:0] byte_t;\n"
      "  byte_t v;\n"
      "  initial begin\n"
      "    v = 8'd42;\n"
      "    $display(\"%0d\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("42"), std::string::npos);
}

TEST(SysTask, TimeSpecifierAppliesTimeformatFromSource) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  initial begin\n"
      "    $timeformat(-9, 2, \" ns\", 6);\n"
      "    $display(\"%t\", 7);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("7.00"), std::string::npos);
  EXPECT_NE(out.find("ns"), std::string::npos);
}

TEST(SysTask, BareUnpackedByteArrayRendersAsCharacterString) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  byte s[0:4];\n"
      "  initial begin\n"
      "    s[0] = 8'd104; s[1] = 8'd101; s[2] = 8'd108;\n"
      "    s[3] = 8'd108; s[4] = 8'd111;\n"
      "    $display(s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("hello"), std::string::npos);
}

TEST(SysTask, BareUnpackedNonByteArrayIsIllegal) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int arr[0:2];\n"
      "  initial begin\n"
      "    arr[0] = 1; arr[1] = 2; arr[2] = 3;\n"
      "    $display(arr);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  std::ostringstream captured;
  std::streambuf* old_buf = std::cout.rdbuf(captured.rdbuf());
  LowerAndRun(design, f);
  std::cout.rdbuf(old_buf);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unformatted unpacked argument", 5, "21.2.1.1"));
  EXPECT_EQ(captured.str().find('2'), std::string::npos);
}

TEST(SysTask, IntegerSpecifierOnUnpackedArrayIsIllegal) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int arr[0:2];\n"
      "  initial begin\n"
      "    arr[0] = 1; arr[1] = 2; arr[2] = 3;\n"
      "    $display(\"%d\", arr);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  std::ostringstream captured;
  std::streambuf* old_buf = std::cout.rdbuf(captured.rdbuf());
  LowerAndRun(design, f);
  std::cout.rdbuf(old_buf);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 5,
                            "21.2.1.1"));
}

TEST(SysTask, BareUnpackedNonByteArrayNames21_2_1_1) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int nums[0:1];\n"
      "  initial begin\n"
      "    nums[0] = 4; nums[1] = 5;\n"
      "    $display(nums);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  std::ostringstream sink;
  std::streambuf* saved = std::cout.rdbuf(sink.rdbuf());
  LowerAndRun(design, f);
  std::cout.rdbuf(saved);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unformatted unpacked argument", 5, "21.2.1.1"));
}

TEST(SysTask, IntegerSpecifierOnUnpackedArrayNames21_2_1_1) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int nums[0:1];\n"
      "  initial begin\n"
      "    nums[0] = 6; nums[1] = 7;\n"
      "    $display(\"%d\", nums);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  std::ostringstream sink;
  std::streambuf* saved = std::cout.rdbuf(sink.rdbuf());
  LowerAndRun(design, f);
  std::cout.rdbuf(saved);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 5,
                            "21.2.1.1"));
}

TEST(SysTask, ExpressionAfterATemplateWithoutConversionsPrintsInDecimal) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  initial begin\n"
      "    a = 42;\n"
      "    $display(\"x\", a);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "x 42\n");
}

TEST(SysTask, TemplateTakesAsManyArgumentsAsItHasConversions) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  int a = 5;\n"
      "  initial $display(\"%0d\", a, \"y%0d\", \"B\");\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5y66\n");
}

TEST(SysTask, ScopeAndPercentSpecsTakeNoArgument) {
  SimFixture f;
  std::string out = CaptureDisplayOutput(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  initial begin\n"
      "    a = 7;\n"
      "    $display(\"%m%%\", a);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "t%  7\n");
}

TEST(SysTask, RealSpecifierShowsAnIntegralOperandsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  parameter P = 5;\n"
                       "  int si = -3;\n"
                       "  logic [3:0] u = 4'hF;\n"
                       "  logic [3:0] xz = 4'b1x0z;\n"
                       "  initial $display(\"%f %f %f %f %e %g\",\n"
                       "                   P, si, u, xz, -3, 2);\n"
                       "endmodule\n",
                       f),
            "5.000000 -3.000000 15.000000 8.000000 -3.000000e+00 2\n");
}

}  // namespace
