#include <fcntl.h>
#include <gtest/gtest.h>
#include <stdio.h>
#include <unistd.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <string>

#include "fixture_memory_files.h"
#include "fixture_simulator.h"
#include "simulator/sim_context_file_tables.h"

using namespace delta;

namespace {

std::string Scanned(const std::string& declarations, const std::string& body) {
  SimFixture f;
  return RunCapture("module t;\n  integer n = 9, m = 9;\n" + declarations +
                        "  initial begin\n" + body + "  end\nendmodule\n",
                    f);
}

std::string ScannedStrength(const std::string& text) {
  return Scanned("  reg r = 1'b0;\n",
                 "    n = $sscanf(\"" + text +
                     "\", \"%v\", r);\n    $display(\"%0d %b\", n, r);\n");
}

std::string ReadFromAPipe(const std::string& content, bool writer_closes,
                          const std::string& body) {
  constexpr uint32_t kDescriptor = 0x80000003;
  std::array<int, 2> ends{-1, -1};
  EXPECT_EQ(pipe(ends.data()), 0);
  EXPECT_EQ(fcntl(ends[0], F_SETFL, O_NONBLOCK), 0);
  EXPECT_EQ(
      static_cast<std::size_t>(write(ends[1], content.data(), content.size())),
      content.size());
  if (writer_closes) close(ends[1]);
  SimFixture f;
  f.ctx.FileTables().descriptors[kDescriptor] = fdopen(ends[0], "r");
  f.ctx.FileTables().readable.insert(kDescriptor);
  std::string out = RunCapture(
      "module t;\n  integer fd = 32'h8000_0003;\n  integer n, m, a, b;\n"
      "  initial begin\n" +
          body + "  end\nendmodule\n",
      f);
  if (!writer_closes) close(ends[1]);
  return out;
}

TEST(ScanFields, DecimalFillsADestinationWiderThanSixtyFourBits) {
  EXPECT_EQ(Scanned("  reg [127:0] v, w;\n",
                    "    n = $sscanf(\"18446744073709551617\", \"%d\", v);\n"
                    "    m = $sscanf(\"-1\", \"%d\", w);\n"
                    "    $display(\"%0d %h %0d %h\", n, v, m, w);\n"),
            "1 00000000000000010000000000000001 "
            "1 ffffffffffffffffffffffffffffffff\n");
}

TEST(ScanFields, DecimalTakesAPlusSignAndUnderscores) {
  EXPECT_EQ(Scanned("  integer a, b;\n",
                    "    n = $sscanf(\"+7 1_000\", \"%d %d\", a, b);\n"
                    "    $display(\"%0d %0d %0d\", n, a, b);\n"),
            "2 7 1000\n");
}

TEST(ScanFields, ANumberDoesNotStartWithAnUnderscore) {
  EXPECT_EQ(Scanned("  integer a = 5;\n",
                    "    n = $sscanf(\"_1\", \"%b\", a);\n"
                    "    m = $sscanf(\"_1\", \"%d\", a);\n"
                    "    $display(\"%0d %0d %0d\", n, m, a);\n"),
            "0 0 5\n");
}

TEST(ScanFields, AStringTooLongForItsVariableKeepsItsLastCharacters) {
  EXPECT_EQ(Scanned("  reg [15:0] v;\n",
                    "    n = $sscanf(\"abcd\", \"%s\", v);\n"
                    "    $display(\"%0d %s\", n, v);\n"),
            "1 cd\n");
}

TEST(ScanFields, AStringVariableTakesTheLengthOfTheNumber) {
  EXPECT_EQ(
      Scanned("  string s, t = \"z\", u = \"zz\";\n",
              "    n = $sscanf(\"16706\", \"%d\", s);\n"
              "    m = $sscanf(\"414243 x\", \"%h %b\", t, u);\n"
              "    $display(\"%0d %0d [%s] [%s] [%s]\", n, m, s, t, u);\n"),
      "1 2 [AB] [ABC] []\n");
}

TEST(ScanFields, ARealFieldIsRoundedIntoAnIntegralVariable) {
  EXPECT_EQ(Scanned("  integer i, j;\n",
                    "    n = $sscanf(\"2.6 -1.5\", \"%f %f\", i, j);\n"
                    "    $display(\"%0d %0d %0d\", n, i, j);\n"),
            "2 3 -2\n");
}

TEST(ScanFields, AnIntegerFieldIsConvertedForARealVariable) {
  EXPECT_EQ(Scanned("  real r; shortreal s;\n",
                    "    n = $sscanf(\"-7 12\", \"%d %d\", r, s);\n"
                    "    $display(\"%0d %g %g\", n, r, s);\n"),
            "2 -7 12\n");
}

TEST(ScanFields, UnknownDigitsBecomeZeroInATwoStateVariable) {
  EXPECT_EQ(Scanned("  bit [1:0] b; int i = 3;\n",
                    "    n = $sscanf(\"1x x\", \"%b %d\", b, i);\n"
                    "    $display(\"%0d %b %0d\", n, b, i);\n"),
            "2 10 0\n");
}

TEST(ScanFields, AnIndexWithASideEffectIsEvaluatedOnce) {
  EXPECT_EQ(Scanned("  int a[4]; int i = 0;\n",
                    "    n = $sscanf(\"7 8\", \"%d %d\", a[i++], a[i++]);\n"
                    "    $display(\"%0d %0d %0d %0d\", n, a[0], a[1], i);\n"),
            "2 7 8 2\n");
}

TEST(ScanFields, RealFieldsTakeEveryFormOfTheTable) {
  EXPECT_EQ(
      Scanned("  real a, b, c, d, e;\n",
              "    n = $sscanf(\"5. .5 -1.5E+2 2e3 +25e-1\",\n"
              "                \"%f %e %g %f %f\", a, b, c, d, e);\n"
              "    $display(\"%0d %g %g %g %g %g\", n, a, b, c, d, e);\n"),
      "5 5 0.5 -150 2000 2.5\n");
}

TEST(ScanFields, RealFieldsRefuseTextThatIsNoNumber) {
  EXPECT_EQ(Scanned("  real r = 4.5; integer a, b, c;\n",
                    "    n = $sscanf(\"inf\", \"%f\", r);\n"
                    "    m = $sscanf(\"nan\", \"%g\", r);\n"
                    "    a = $sscanf(\"-x\", \"%e\", r);\n"
                    "    b = $sscanf(\".x\", \"%f\", r);\n"
                    "    c = $sscanf(\"e5\", \"%t\", r);\n"
                    "    $display(\"%0d %0d %0d %0d %0d %g\", n, m, a, b, c,\n"
                    "             r);\n"),
            "0 0 0 0 0 4.5\n");
}

TEST(ScanFields, ARealFieldEndsBeforeWhatDoesNotBelongToIt) {
  EXPECT_EQ(Scanned("  real r; string s;\n",
                    "    n = $sscanf(\"0x10\", \"%f%s\", r, s);\n"
                    "    $display(\"%0d %g %s\", n, r, s);\n"
                    "    n = $sscanf(\"1e\", \"%f%s\", r, s);\n"
                    "    $display(\"%0d %g %s\", n, r, s);\n"
                    "    n = $sscanf(\"2e+\", \"%f%s\", r, s);\n"
                    "    $display(\"%0d %g %s\", n, r, s);\n"
                    "    n = $sscanf(\"1.55\", \"%3f%s\", r, s);\n"
                    "    $display(\"%0d %g %s\", n, r, s);\n"),
            "2 0 x10\n2 1 e\n2 2 e+\n2 1.5 5\n");
}

TEST(ScanFields, StrengthsOfTheTablesMatch) {
  for (const char* text : {"St0", "Su0", "La0", "Me0", "Sm0", "650"})
    EXPECT_EQ(ScannedStrength(text), "1 0\n") << text;
  for (const char* text : {"Pu1", "We1", "521"})
    EXPECT_EQ(ScannedStrength(text), "1 1\n") << text;
  for (const char* text : {"StX", "PuH", "WeL", "65X"})
    EXPECT_EQ(ScannedStrength(text), "1 x\n") << text;
  EXPECT_EQ(ScannedStrength("HiZ"), "1 z\n");
}

TEST(ScanFields, TextThatIsNoStrengthDoesNotMatch) {
  for (const char* text :
       {"zz1", "Hi1", "StZ", "65L", "Stx", "681", "S 1", "hiZ"})
    EXPECT_EQ(ScannedStrength(text), "0 0\n") << text;
}

TEST(ScanFields, ACharacterFieldIsOneCharacterWhateverItsWidth) {
  EXPECT_EQ(Scanned("  reg [31:0] c; string s;\n",
                    "    n = $sscanf(\"abc\", \"%3c%s\", c, s);\n"
                    "    $display(\"%0d %h %s\", n, c, s);\n"
                    "    n = $sscanf(\"abc\", \"%c%s\", c, s);\n"
                    "    $display(\"%0d %h %s\", n, c, s);\n"),
            "2 00000061 bc\n2 00000061 bc\n");
}

TEST(ScanFields, AnEmptyStringEndsBeforeTheFirstConversion) {
  EXPECT_EQ(Scanned("  string e = \"\"; string s = \"k\"; reg [7:0] c = 1;\n"
                    "  integer a, b;\n",
                    "    n = $sscanf(e, \"%c\", c);\n"
                    "    m = $sscanf(e, \" %d\", c);\n"
                    "    a = $sscanf(e, \"%s\", s);\n"
                    "    b = $sscanf(e, \"x\");\n"
                    "    $display(\"%0d %0d %0d %0d %0d %s\", n, m, a, b, c,\n"
                    "             s);\n"),
            "-1 -1 -1 -1 1 k\n");
}

TEST(ScanFields, AnEmptyStringLiteralIsANullCharacter) {
  EXPECT_EQ(Scanned("  reg [7:0] c = 1;\n",
                    "    n = $sscanf(\"\", \"%c\", c);\n"
                    "    m = $sscanf(\"\", \"%d\", c);\n"
                    "    $display(\"%0d %0d %0d\", n, m, c);\n"),
            "1 -1 0\n");
}

TEST(ScanFields, NullCharactersOfTheStringAreReadAsTheyAre) {
  EXPECT_EQ(Scanned("  reg [7:0] a, b, c; reg [31:0] u, z;\n",
                    "    n = $sscanf(24'h410042, \"%c%c%c\", a, b, c);\n"
                    "    $display(\"%0d %h %h %h\", n, a, b, c);\n"
                    "    n = $sscanf(12'h041, \"%c%c\", a, b);\n"
                    "    $display(\"%0d %h %h\", n, a, b);\n"
                    "    n = $sscanf(32'h11003344, \"%u\", u);\n"
                    "    m = $sscanf(64'h11003344_00000000, \"%z\", z);\n"
                    "    $display(\"%0d %h %0d %h\", n, u, m, z);\n"),
            "3 41 00 42\n2 00 41\n1 44330011 1 44330011\n");
}

TEST(ScanFields, EveryKindOfByteArrayIsReadAsText) {
  EXPECT_EQ(Scanned("  byte f[3] = '{8'h41, 8'h00, 8'h42};\n"
                    "  byte q[$] = {8'h34, 8'h32};\n"
                    "  byte d[] = {8'h35, 8'h36};\n"
                    "  reg [7:0] a, b, c; integer i, j;\n",
                    "    n = $sscanf(f, \"%c%c%c\", a, b, c);\n"
                    "    $display(\"%0d %h %h %h\", n, a, b, c);\n"
                    "    n = $sscanf(q, \"%d\", i);\n"
                    "    m = $sscanf(d, \"%d\", j);\n"
                    "    $display(\"%0d %0d %0d %0d\", n, i, m, j);\n"),
            "3 41 00 42\n1 42 1 56\n");
}

TEST(ScanFields, AnAssociativeArrayOfByteIsReadInIndexOrder) {
  EXPECT_EQ(Scanned("  byte a[int] = '{5:8'h32, 4:8'h34, -1:8'h2d};\n"
                    "  integer i;\n",
                    "    n = $sscanf(a, \"%d\", i);\n"
                    "    $display(\"%0d %0d\", n, i);\n"),
            "1 -42\n");
}

TEST(ScanFields, UnformattedDataFillsEveryWordOrFails) {
  EXPECT_EQ(
      Scanned("  reg [95:0] u = 0; logic [63:0] z = 0; reg [31:0] k = 5;\n",
              "    n = $sscanf(96'h01020304_05060708_090a0b0c, \"%u\", u);\n"
              "    $display(\"%0d %h\", n, u);\n"
              "    n = $sscanf(128'h01020304_10000000_05060708_00000080,\n"
              "                \"%z\", z);\n"
              "    $display(\"%0d %b\", n, z[63:60]);\n"
              "    $display(\"%b %h\", z[4:0], z[59:32]);\n"
              "    n = $sscanf(16'h1122, \"%u\", k);\n"
              "    m = $sscanf(32'h11223344, \"%2u\", k);\n"
              "    $display(\"%0d %0d %0d\", n, m, k);\n"),
      "1 0c0b0a090807060504030201\n1 z000\nz0001 8070605\n-1 0 5\n");
}

TEST(ScanFields, ASuppressedFieldOfEachKindIsPassedOver) {
  EXPECT_EQ(Scanned("  integer k;\n",
                    "    n = $sscanf(\"ab 1.5 101 St1 -3 y 7\",\n"
                    "                \"%*s %*f %*b %*v %*d %*c %d\", k);\n"
                    "    $display(\"%0d %0d\", n, k);\n"),
            "1 7\n");
}

TEST(ScanFields, ACallWithEveryConversionSuppressedStillScans) {
  EXPECT_EQ(Scanned("  integer k = 8;\n",
                    "    n = $sscanf(\"12\", \"%*d\");\n"
                    "    m = $sscanf(\" \", \"%*d\");\n"
                    "    $display(\"%0d %0d\", n, m);\n"
                    "    n = $sscanf(\"12\", \"%*d\", k);\n"
                    "    $display(\"%0d %0d\", n, k);\n"),
            "0 -1\n0 8\n");
}

TEST(ScanFields, ASuppressedUnformattedFieldTakesNoArgument) {
  EXPECT_EQ(Scanned("  integer k;\n",
                    "    n = $sscanf(\"7abcd\", \"%d%*u\", k);\n"
                    "    m = $sscanf(32'h11223344, \"%*u\");\n"
                    "    $display(\"%0d %0d %0d\", n, k, m);\n"),
            "1 7 0\n");
}

TEST(ScanFields, AFormatIsReadFromAStringAnIntegralOrAConcatenation) {
  EXPECT_EQ(Scanned("  string f = \"%h\"; reg [39:0] p = \"%d %h\";\n"
                    "  integer k, j;\n",
                    "    n = $sscanf(\"2a\", f, k);\n"
                    "    $display(\"%0d %0h\", n, k);\n"
                    "    n = $sscanf(\"7 1b\", p, k, j);\n"
                    "    $display(\"%0d %0d %0h\", n, k, j);\n"
                    "    n = $sscanf(\"3c\", {\"%\", \"h\"}, k);\n"
                    "    $display(\"%0d %0h\", n, k);\n"),
            "1 2a\n2 7 1b\n1 3c\n");
}

TEST(ScanFields, CarriageReturnAndVerticalTabAreNotWhiteSpace) {
  EXPECT_EQ(Scanned("  string s, v; integer a = 1, b = 2; real r = 3.0;\n",
                    "    n = $sscanf(\"a\\015b\", \"%s\", s);\n"
                    "    m = $sscanf(\"a\\vb\", \"%s\", v);\n"
                    "    $display(\"%0d %0d %0d %0d\", n, s.len(), m,\n"
                    "             v.len());\n"
                    "    n = $sscanf(\"\\0157\", \"%d\", a);\n"
                    "    m = $sscanf(\"\\0151.5\", \"%f\", r);\n"
                    "    $display(\"%0d %0d %0d %g\", n, a, m, r);\n"
                    "    n = $sscanf(\"4\\015 5\", \"%d %d\", a, b);\n"
                    "    $display(\"%0d %0d %0d\", n, a, b);\n"),
            "1 3 1 3\n0 1 0 3\n1 4 2\n");
}

TEST(ScanFields, BlankTabNewlineAndFormfeedAreWhiteSpace) {
  EXPECT_EQ(Scanned("  integer a, b;\n",
                    "    n = $sscanf(\" \\t\\n\\f7\\f\\n\\t 8\",\n"
                    "                \"%d\\f%d\", a, b);\n"
                    "    $display(\"%0d %0d %0d\", n, a, b);\n"),
            "2 7 8\n");
}

TEST(ScanFields, EscapeSequencesOfALiteralAreDecoded) {
  EXPECT_EQ(Scanned("  integer a, b, c, d; reg [7:0] e;\n",
                    "    n = $sscanf(\"1 2\", \"%d\\t%d\", a, b);\n"
                    "    m = $sscanf(\"A7\", \"\\x41%d\", c);\n"
                    "    $display(\"%0d %0d %0d %0d %0d\", n, a, b, m, c);\n"
                    "    n = $sscanf(\"3\\t4\", \"%d %d\", c, d);\n"
                    "    m = $sscanf(\"5 x\", \"%d\\0%c\", a, e);\n"
                    "    $display(\"%0d %0d %0d %0d %h\", n, c, d, m, e);\n"),
            "2 1 2 1 7\n2 3 4 2 78\n");
  EXPECT_EQ(RunReading("5\nx", "  integer n, k, c;\n",
                       "    n = $fscanf(fd, \"%d\\n\", k);\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %0d %0d\", n, k, c);\n"),
            "1 5 120\n");
}

TEST(ScanFields, NothingFollowsAConversionThatMetTheEnd) {
  EXPECT_EQ(Scanned("  integer k; string s = \"was\";\n",
                    "    n = $sscanf(\"5\", \"%d%m\", k, s);\n"
                    "    $display(\"%0d %s\", n, s);\n"
                    "    n = $sscanf(\"5 \", \"%d%m\", k, s);\n"
                    "    $display(\"%0d %s\", n, s);\n"),
            "1 was\n2 t\n");
}

TEST(ScanFields, ACallThatTheStandardLeavesOpenLetsTheRunGoOn) {
  EXPECT_EQ(Scanned("  integer k;\n",
                    "    n = $sscanf(\"1 2\", \"%d %d\", k);\n"
                    "    n = $sscanf(\"1\", \"%y\", k);\n"
                    "    n = $sscanf(\"1\", \"%\", k);\n"
                    "    $display(\"on\");\n"),
            "on\n");
}

TEST(ScanFields, AFileKeepsWhatTheFormatDidNotMatch) {
  EXPECT_EQ(RunReading("12 34xy", "  integer n, m, k, c;\n",
                       "    n = $fscanf(fd, \"%*d\");\n"
                       "    m = $fscanf(fd, \"%d\", k);\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %0d %0d %0d\", n, m, k, c);\n"),
            "0 1 34 120\n");
  EXPECT_EQ(RunReading("abc", "  integer n, c;\n",
                       "    n = $fscanf(fd, \"ab\");\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %0d\", n, c);\n"),
            "0 99\n");
  EXPECT_EQ(RunReading("1e+x", "  integer n, c; real r;\n",
                       "    n = $fscanf(fd, \"%f\", r);\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %g %0d\", n, r, c);\n"),
            "1 1 101\n");
}

TEST(ScanFields, AFileOfWhiteSpaceEndsBeforeTheFirstConversion) {
  EXPECT_EQ(RunReading("12", "  integer n;\n",
                       "    n = $fscanf(fd, \"%*d\");\n"
                       "    $display(\"%0d\", n);\n"),
            "0\n");
  EXPECT_EQ(RunReading(" \n", "  integer n;\n",
                       "    n = $fscanf(fd, \"%*d\");\n"
                       "    $display(\"%0d\", n);\n"),
            "-1\n");
}

TEST(ScanFields, AFileKeepsToTheSameWhiteSpace) {
  EXPECT_EQ(RunReading("\r7", "  integer n, k = 1;\n",
                       "    n = $fscanf(fd, \"%d\", k);\n"
                       "    $display(\"%0d %0d\", n, k);\n"),
            "0 1\n");
  EXPECT_EQ(RunReading("\f\t7", "  integer n, k = 1;\n",
                       "    n = $fscanf(fd, \"%d\", k);\n"
                       "    $display(\"%0d %0d\", n, k);\n"),
            "1 7\n");
}

TEST(ScanFields, FeofFollowsOnlyAReadThatMetTheEnd) {
  EXPECT_EQ(RunReading("12", "  integer n, k;\n",
                       "    n = $fscanf(fd, \"%2d\", k);\n"
                       "    $display(\"%0d %0d %0d\", n, k, $feof(fd) != 0);\n"
                       "    n = $fscanf(fd, \"%d\", k);\n"
                       "    $display(\"%0d %0d\", n, $feof(fd) != 0);\n"),
            "1 12 0\n-1 1\n");
  EXPECT_EQ(
      RunReading("12", "  integer n, k;\n",
                 "    n = $fscanf(fd, \"%d\", k);\n"
                 "    $display(\"%0d %0d %0d\", n, k, $feof(fd) != 0);\n"),
      "1 12 1\n");
  EXPECT_EQ(RunReading("St1", "  integer n; reg r;\n",
                       "    n = $fscanf(fd, \"%v\", r);\n"
                       "    $display(\"%0d %b %0d\", n, r, $feof(fd) != 0);\n"),
            "1 1 0\n");
}

TEST(ScanFields, AFormatWithUnknownBitsReadsNothing) {
  EXPECT_EQ(RunReading("42", "  integer n, k = 6; reg [15:0] bad = 16'hxx64;\n",
                       "    n = $fscanf(fd, bad, k);\n"
                       "    $display(\"%0d %0d %0d\", n, k, $fgetc(fd));\n"),
            "-1 6 52\n");
}

TEST(ScanFields, ADescriptorNotOpenForReadingConvertsNothing) {
  MemoryFiles files;
  files.Writes(0x80000003);
  EXPECT_EQ(RunCapture("module t;\n"
                       "  integer n, k = 6;\n"
                       "  initial begin\n"
                       "    n = $fscanf(32'h8000_0003, \"%d\", k);\n"
                       "    $display(\"%0d %0d\", n, k);\n"
                       "  end\n"
                       "endmodule\n",
                       files.f),
            "0 6\n");
}

TEST(ScanFields, APipeKeepsWhatTheFormatDidNotMatch) {
  EXPECT_EQ(ReadFromAPipe("1 2", true,
                          "    n = $fscanf(fd, \"%d\", a);\n"
                          "    m = $fscanf(fd, \"%d\", b);\n"
                          "    $display(\"%0d %0d %0d %0d\", n, a, m, b);\n"),
            "1 1 1 2\n");
  EXPECT_EQ(ReadFromAPipe("1x", true,
                          "    n = $fscanf(fd, \"%d\", a);\n"
                          "    b = $fgetc(fd);\n"
                          "    $display(\"%0d %0d %0d\", n, a, b);\n"),
            "1 1 120\n");
}

TEST(ScanFields, APipeIsReadOnlyAsFarAsTheFormatNeeds) {
  EXPECT_EQ(ReadFromAPipe("3 ", false,
                          "    n = $fscanf(fd, \"%d\", a);\n"
                          "    $display(\"%0d %0d %0d\", n, a, $feof(fd));\n"),
            "1 3 0\n");
}

}  // namespace
