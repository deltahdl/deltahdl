#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(StringFormatTaskSim, SwriteWritesToStringVariable) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $swrite(s, \"x=%0d y=%0d\", 7, 11);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "x=7 y=11\n");
}

TEST(StringFormatTaskSim, SwriteSuffixSelectsRadix) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  logic [7:0] h;\n"
      "  logic [7:0] o;\n"
      "  logic [3:0] b;\n"
      "  initial begin\n"
      "    h = 8'hab; o = 8'o17; b = 4'b1010;\n"
      "    $swriteh(s, h); $display(\"%s\", s);\n"
      "    $swriteo(s, o); $display(\"%s\", s);\n"
      "    $swriteb(s, b); $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "ab\n017\n1010\n");
}

TEST(StringFormatTaskSim, SformatUsesSecondArgAsFormat) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $sformat(s, \"data is %0d\", 123);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "data is 123\n");
}

TEST(StringFormatTaskSim, SformatLaterStringArgIsNotFormat) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $sformat(s, \"tag=%s\", \"raw %d nope\");\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "tag=raw %d nope\n");
}

TEST(StringFormatTaskSim, SformatFormatArgFromStringVariable) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string fmt;\n"
      "  string s;\n"
      "  initial begin\n"
      "    fmt = \"n=%0d\";\n"
      "    $sformat(s, fmt, 9);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "n=9\n");
}

TEST(StringFormatTaskSim, SformatSupportsCharacterSpecifier) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $sformat(s, \"ch=%c\", 65);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "ch=A\n");
}

TEST(StringFormatTaskSim, SformatConsumesArgsInOrder) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $sformat(s, \"a=%0d, b=%s, c=%0d\", 1, \"two\", 3);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "a=1, b=two, c=3\n");
}

TEST(StringFormatTaskSim, SformatfReturnsFormattedResult) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    s = $sformatf(\"val=%0d\", 42);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "val=42\n");
}

TEST(StringFormatTaskSim, SwriteByteOrderingIntoExactWidthVector) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [31:0] v;\n"
      "  initial begin\n"
      "    $swrite(v, \"ABCD\");\n"
      "    $display(\"%h\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "41424344\n");
}

TEST(StringFormatTaskSim, SwriteTruncatesNarrowerDestination) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [15:0] v;\n"
      "  initial begin\n"
      "    $swrite(v, \"ABCD\");\n"
      "    $display(\"%h\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4344\n");
}

TEST(StringFormatTaskSim, SformatRightJustifiesWiderDestination) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [31:0] v;\n"
      "  initial begin\n"
      "    $sformat(v, \"AB\");\n"
      "    $display(\"%h\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "00004142\n");
}

TEST(StringFormatTaskSim, SformatArgCountMismatchWarnsAndContinues) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $sformat(s, \"a=%0d b=%0d\", 1);\n"
      "    $display(\"done %s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_GT(WarningCount(f.diag), 0u);
  EXPECT_NE(out.find("done "), std::string::npos);
}

TEST(StringFormatTaskSim, SwriteIntoUnpackedByteArrayLeftToRight) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  byte b [0:3];\n"
      "  initial begin\n"
      "    $swrite(b, \"ABCD\");\n"
      "    $display(b);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "ABCD\n");
}

TEST(StringFormatTaskSim, SformatIntoUnpackedByteArrayPadsRemainder) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  byte b [0:3];\n"
      "  initial begin\n"
      "    $sformat(b, \"v%0d\", 7);\n"
      "    $display(b);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "v7\n");
}

TEST(StringFormatTaskSim, SwriteBareExpressionRendersDecimal) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  logic [7:0] v;\n"
      "  initial begin\n"
      "    v = 8'd255;\n"
      "    $swrite(s, v);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "255\n");
}

TEST(StringFormatTaskSim, SwriteIntoDescendingUnpackedByteArray) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  byte b [3:0];\n"
      "  initial begin\n"
      "    $swrite(b, \"ABCD\");\n"
      "    $display(\"%c%c%c%c\", b[0], b[1], b[2], b[3]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "DCBA\n");
}

TEST(StringFormatTaskSim, SformatFormatArgFromIntegralExpression) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [39:0] fmt;\n"
      "  string s;\n"
      "  initial begin\n"
      "    fmt = \"n=%0d\";\n"
      "    $sformat(s, fmt, 5);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "n=5\n");
}

TEST(StringFormatTaskSim, SformatFormatArgFromByteArray) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  byte fmt [0:3];\n"
      "  string s;\n"
      "  initial begin\n"
      "    fmt[0] = \"%\"; fmt[1] = \"0\"; fmt[2] = \"d\"; fmt[3] = \"!\";\n"
      "    $sformat(s, fmt, 5);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5!\n");
}

TEST(StringFormatTaskSim, SformatTooManyArgsWarnsAndContinues) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $sformat(s, \"only=%0d\", 1, 2, 3);\n"
      "    $display(\"done %s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_GT(WarningCount(f.diag), 0u);
  EXPECT_NE(out.find("done only=1"), std::string::npos);
}

TEST(StringFormatTaskSim, SformatfUsableAsExpressionArgument) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  initial $display(\"%s\", $sformatf(\"val=%0d\", 42));\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "val=42\n");
}

TEST(StringFormatTaskSim, ArgCountMismatchWarningNames21_3_3) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial $sformat(s, \"x=%0d y=%0d\", 4);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "does not match supplied argument count", 3,
                              "21.3.3"));
}

TEST(StringFormatTaskSim, SformatDestinationWakesAnEventControlOnIt) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  reg [8*8:1] s;\n"
      "  integer hits;\n"
      "  always @(s) hits = hits + 1;\n"
      "  initial begin\n"
      "    hits = 0;\n"
      "    #1 $sformat(s, \"%0d\", 42);\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "hits");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(StringFormatTaskSim, SformatfResultDisplaysAsText) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int v = 5;\n"
      "  initial $display($sformatf(\"e %0d\", v));\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "e 5\n");
}

TEST(StringFormatTaskSim, SformatfAndSformatFormatAggregatesWithP) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct packed {logic [3:0] hi; logic [3:0] lo;} ps_t;\n"
      "  typedef struct {int a; int b;} us_t;\n"
      "  ps_t v = '{hi:5, lo:6};\n"
      "  us_t u = '{1, 2};\n"
      "  string s;\n"
      "  initial begin\n"
      "    s = $sformatf(\"%p\", v);\n"
      "    $display(s);\n"
      "    $sformat(s, \"<%p>\", u);\n"
      "    $display(s);\n"
      "    s = $sformatf(\"%4b|%e|%c|%0d%%\", 4'd5, 1.5, 90, 100);\n"
      "    $display(s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "'{hi:5, lo:6}\n<'{a:1, b:2}>\n0101|1.500000e+00|Z|100%\n");
}

TEST(StringFormatTaskSim, StringMethodsOnSformatfResult) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s = \"abcd\";\n"
      "  initial begin\n"
      "    $display(\"%0d\", $sformatf(\"%s\", s).len());\n"
      "    $display(\"%s\", $sformatf(\"x%sy\", s).substr(1, 2).toupper());\n"
      "    $display(\"%0d\", $sformatf(\"%0d\", 12345).atoi() + 1);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4\nAB\n12346\n");
}

TEST(StringFormatTaskSim, SformatfResultPrintsAsTextWhateverItsFormat) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C; string f = \"k=%0d\"; endclass\n"
      "  C c = new;\n"
      "  string fmt = \"m=%0d\";\n"
      "  initial begin\n"
      "    $display($sformatf(fmt, 4));\n"
      "    $display($sformatf(c.f, 5));\n"
      "    $display($sformatf(\"outer(%s)\", $sformatf(\"inner %0d\", 9)));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "m=4\nk=5\nouter(inner 9)\n");
}

TEST(StringFormatTaskSim, SwriteAndSformatWriteClassProperties) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C;\n"
      "    string s;\n"
      "    logic [31:0] w;\n"
      "    function void fill; $swrite(s, \"v=%0d s=%s\", 5, \"ab\"); "
      "endfunction\n"
      "  endclass\n"
      "  C c = new, d = new;\n"
      "  initial begin\n"
      "    c.fill();\n"
      "    $display(c.s);\n"
      "    $swrite(d.s, \"h=%0d\", 12);\n"
      "    $sformat(d.w, \"%s\", \"ab\");\n"
      "    $display(\"[%s] %h\", d.s, d.w);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "v=5 s=ab\n[h=12] 00006162\n");
}

TEST(StringFormatTaskSim, AStringElementOrMemberTakesTheLengthOfTheText) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string names [2];\n"
      "  struct { int k; string s; } u;\n"
      "  initial begin\n"
      "    names[1] = \"z\";\n"
      "    $swrite(names[1], \"abc\");\n"
      "    $sformat(names[0], \"%0d\", 1234);\n"
      "    $swrite(u.s, \"de\");\n"
      "    $display(\"[%s] [%s] [%s]\", names[1], names[0], u.s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "[abc] [1234] [de]\n");
}

TEST(StringFormatTaskSim, SwriteFamilyMixesLiteralsAndExpressionsAsFwrite) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    a = 8'd5; b = 8'hff;\n"
      "    $swrite(s, \"a=\", a, \" b=%h\", b, \" end\"); $display(\"[%s]\", "
      "s);\n"
      "    $swriteh(s, \"a=\", a, \" b=\", b); $display(\"[%s]\", s);\n"
      "    $swriteb(s, a, \" and %d\", b, \";\"); $display(\"[%s]\", s);\n"
      "    $swriteo(s, \"a=\", a, \" b=%d\", b); $display(\"[%s]\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "[a=  5 b=ff end]\n[a=05 b=ff]\n[00000101 and 255;]\n"
            "[a=005 b=255]\n");
}

TEST(StringFormatTaskSim, SformatfTooFewArgsWarnsAndContinues) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    s = $sformatf(\"a=%0d b=%0d\", 1);\n"
      "    $display(\"after\");\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "does not match supplied argument count", 4,
                              "21.3.3"));
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "after\n");
}

TEST(StringFormatTaskSim, SformatfTooManyArgsWarnsAndContinues) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    s = $sformatf(\"a=%0d\", 1, 2);\n"
      "    $display(\"after\");\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "does not match supplied argument count", 4,
                              "21.3.3"));
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "after\n");
}

TEST(StringFormatTaskSim, RunTimeFormatMismatchWarnsAndContinues) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s, fmt;\n"
      "  initial begin\n"
      "    fmt = \"a=%0d b=%0d\";\n"
      "    $sformat(s, fmt, 1);\n"
      "    s = $sformatf(fmt, 1, 2, 3);\n"
      "    $display(\"after\");\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "does not match supplied argument count", 5,
                              "21.3.3"));
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "does not match supplied argument count", 6,
                              "21.3.3"));
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "after\n");
}

TEST(StringFormatTaskSim, ARunTimeFormatKeepsTheTextThatIsNoSpecifier) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string s, fmt;\n"
                       "  initial begin\n"
                       "    fmt = \"%q|%0d|%5.2d|%0d;\";\n"
                       "    $sformat(s, fmt, 1, 2, 3, 4);\n"
                       "    $write(\"%s\", s);\n"
                       "    fmt = \"100%\";\n"
                       "    $write(\"%s\", $sformatf(fmt));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "%q|2|%5.2d|4;100%");
}

TEST(StringFormatTaskSim, RadixSpecifiersMatchTheDisplayTasks) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  logic [11:0] w = 12'h0a5;\n"
      "  initial begin\n"
      "    s = $sformatf(\"%o|%0o|%h|%x|%0h|%0x\", 8'd9, 8'd9, w, w, w, w);\n"
      "    $display(\"%s\", s);\n"
      "    $sformat(s, \"%o|%0o|%h|%x|%0h|%0x\", 8'd9, 8'd9, w, w, w, w);\n"
      "    $display(\"%s\", s);\n"
      "    $display(\"%o|%0o|%h|%x|%0h|%0x\", 8'd9, 8'd9, w, w, w, w);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "011|11|0a5|0a5|a5|a5\n011|11|0a5|0a5|a5|a5\n"
            "011|11|0a5|0a5|a5|a5\n");
}

TEST(StringFormatTaskSim, RealSpecifiersMatchTheDisplayTasks) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    s = $sformatf(\"%f|%g|%0.2f|%e\", 1.5, 0.25, 3.14159, 2.5);\n"
      "    $display(\"%s\", s);\n"
      "    $sformat(s, \"%f|%g|%0.2f|%e\", 1.5, 0.25, 3.14159, 2.5);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "1.500000|0.25|3.14|2.500000e+00\n"
            "1.500000|0.25|3.14|2.500000e+00\n");
}

TEST(StringFormatTaskSim, StrengthSpecifierMatchesTheDisplayTasks) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  wire a = 1'b1;\n"
      "  tri b;\n"
      "  initial begin\n"
      "    #1 s = $sformatf(\"%v|%v\", a, b);\n"
      "    $display(\"%s\", s);\n"
      "    $sformat(s, \"%v|%v\", a, b);\n"
      "    $display(\"%s\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "St1|HiZ\nSt1|HiZ\n");
}

TEST(StringFormatTaskSim, AFormatInADynamicArrayOrQueueOfByteIsRead) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  byte d[] = '{8'h25, 8'h30, 8'h64};\n"
      "  byte q[$] = '{8'h6e, 8'h25, 8'h30, 8'h64};\n"
      "  string s;\n"
      "  initial begin\n"
      "    $sformat(s, q, 7);\n"
      "    $display(\"%s %s\", $sformatf(d, 5), s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5 n7\n");
}

TEST(StringFormatTaskSim, AFormatInAnAssociativeArrayOfByteIsRead) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  byte a[int] = '{9:8'h64, 7:8'h6e, 8:8'h25};\n"
                       "  string s;\n"
                       "  initial begin\n"
                       "    $sformat(s, a, 7);\n"
                       "    $display(\"%s %s\", s, $sformatf(a, 8));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n          7 n          8\n");
}

TEST(StringFormatTaskSim, SwriteTakesTheArgumentsFwriteTakes) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s, u;\n"
      "  initial begin\n"
      "    u = \"text\";\n"
      "    $swrite(s, \"a\", , \"b\"); $display(\"[%s]\", s);\n"
      "    $swriteh(s, , 4'h5); $display(\"[%s]\", s);\n"
      "    $swrite(s, \"x\", ); $display(\"[%s]\", s);\n"
      "    $swriteb(s, u); $display(\"[%s]\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "[a b]\n[ 5]\n[x ]\n[text]\n");
}

TEST(StringFormatTaskSim, TheContentOfAFormatVariableHoldsNoEscapes) {
  for (const char* format :
       {"string f = \"a\\\\nb\"", "logic [31:0] f = \"a\\\\nb\"",
        "byte f [4] = \"a\\\\nb\"", "byte f [] = '{8'h61, 8'h5c, 8'h6e, 8'h62}",
        "byte f [$] = '{8'h61, 8'h5c, 8'h6e, 8'h62}"}) {
    SimFixture f;
    std::string out = RunCapture(std::string("module t;\n  ") + format +
                                     ";\n"
                                     "  string s;\n"
                                     "  initial begin\n"
                                     "    $sformat(s, f);\n"
                                     "    $display(\"%s\", s);\n"
                                     "    $display(\"%s\", $sformatf(f));\n"
                                     "  end\n"
                                     "endmodule\n",
                                 f);
    EXPECT_EQ(out, "a\\nb\na\\nb\n") << format;
  }
}

TEST(StringFormatTaskSim, ABackslashBeforeASpecifierInAVariableIsPrinted) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string f = \"\\\\%0d|\";\n"
      "  string s;\n"
      "  initial begin\n"
      "    $sformat(s, f, 5);\n"
      "    $display(\"%s\", s);\n"
      "    $display(\"%s\", $sformatf(f, 6));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "\\5|\n\\6|\n");
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(StringFormatTaskSim, AnEscapeForThePercentSignOpensASpecifier) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  string s;\n"
      "  initial begin\n"
      "    $sformat(s, \"\\0450d|\", 5); $display(\"%s\", s);\n"
      "    $swrite(s, \"\\x250d|\", 6); $display(\"%s\", s);\n"
      "    $display(\"%s\", $sformatf(\"\\0450d|\\x250d|\", 7, 8));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5|\n6|\n7|8|\n");
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

std::string SwrittenAfterDeclaring(const std::string& arguments,
                                   SimFixture& f) {
  return RunCapture(
      "module t;\n"
      "  typedef struct {int a; int b;} us_t;\n"
      "  us_t u = '{1, 2};\n"
      "  int n [2] = '{3, 4};\n"
      "  byte c [3] = \"abc\";\n"
      "  wire w = 1'b1;\n"
      "  wire [1:0] v = 2'b10;\n"
      "  string s;\n"
      "  initial begin\n"
      "    #1;\n"
      "    $swrite(s, " +
          arguments +
          ");\n"
          "    $display(\"[%s]\", s);\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(StringFormatTaskSim, SwriteFormatsWhatTheDisplayTasksFormat) {
  struct Case {
    const char* arguments;
    const char* written;
  };
  for (const Case& c :
       {Case{.arguments = "\"%p|%p\", u, n",
             .written = "['{a:1, b:2}|'{3, 4}]\n"},
        Case{.arguments = "\"%v|%v\", w, v[0]", .written = "[St1|St0]\n"},
        Case{.arguments = "\"<%s>\", c", .written = "[<abc>]\n"},
        Case{.arguments = "c, \"|\"", .written = "[abc|]\n"}}) {
    SimFixture f;
    EXPECT_EQ(SwrittenAfterDeclaring(c.arguments, f), c.written);
    EXPECT_TRUE(f.diag.Diagnostics().empty()) << c.arguments;
  }
}

TEST(StringFormatTaskSim, SwriteReportsWhatTheDisplayTasksReport) {
  struct Case {
    const char* arguments;
    const char* message;
    const char* subclause;
  };
  for (const Case& c :
       {Case{.arguments = "\"%v\", v",
             .message = "a %v format specification takes a scalar reference",
             .subclause = "21.2.1.4"},
        Case{.arguments = "\"%d\", n",
             .message = "an integer format specifier cannot be applied",
             .subclause = "21.2.1.1"},
        Case{.arguments = "n",
             .message = "unformatted unpacked argument",
             .subclause = "21.2.1.1"}}) {
    SimFixture f;
    SwrittenAfterDeclaring(c.arguments, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), c.message, 11, c.subclause))
        << c.arguments;
  }
  SimFixture f;
  EXPECT_EQ(SwrittenAfterDeclaring("\"%0d|%0d\", 5", f), "[5|]\n");
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(),
      "a string literal has more format specifications than arguments after it",
      11, "21.2.1"));
}

}  // namespace
