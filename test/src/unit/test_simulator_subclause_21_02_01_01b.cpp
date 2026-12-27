#include <gtest/gtest.h>

#include <cstddef>
#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kAggregates =
    "module t;\n"
    "  typedef struct {int a; int b;} s_t;\n"
    "  s_t s = '{1, 2};\n"
    "  int q[$] = {3, 4};\n"
    "  int d[] = '{5, 6};\n"
    "  int aa[int] = '{7:8};\n"
    "  initial begin\n"
    "    #1;\n";

TEST(UnpackedAggregateFormat,
     IntegerSpecifierOnEachUnpackedAggregateIsIllegal) {
  SimFixture f;
  RunCapture(std::string(kAggregates) +
                 "    $display(\"%d\", q);\n"
                 "    $display(\"%h\", d);\n"
                 "    $display(\"%b\", aa);\n"
                 "    $display(\"%d\", s);\n"
                 "  end\n"
                 "endmodule\n",
             f);
  for (int line : {9, 10, 11, 12}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "an integer format specifier cannot be applied",
                              line, "21.2.1.1"))
        << line;
  }
}

TEST(UnpackedAggregateFormat, UnformattedSpecifiersOnAnUnpackedStructAreLegal) {
  SimFixture f;
  RunCapture(std::string(kAggregates) +
                 "    $display(\"%u%z\", s, s);\n"
                 "  end\n"
                 "endmodule\n",
             f);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedAggregateFormat, BareNonByteUnpackedArgumentIsIllegal) {
  SimFixture f;
  RunCapture(std::string(kAggregates) +
                 "    $display(q);\n"
                 "    $display(d);\n"
                 "    $display(aa);\n"
                 "    $display(s);\n"
                 "  end\n"
                 "endmodule\n",
             f);
  for (int line : {9, 10, 11, 12}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "unformatted unpacked argument", line,
                              "21.2.1.1"))
        << line;
  }
}

TEST(UnpackedAggregateFormat, BareByteQueueAndDynamicArrayPrintAsText) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  byte q[$] = {8'h68, 8'h69};\n"
      "  byte d[] = '{8'h6f, 8'h6b};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $display(q);\n"
      "    $display(d);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "hi\nok\n");
}

TEST(UnpackedAggregateFormat,
     APackedUnionTakesEveryIntegerSpecifierAsItsVector) {
  for (const char* spec : {"%h", "%x", "%d", "%o", "%b", "%c", "%u", "%z"}) {
    SimFixture f;
    std::string out = RunCapture(
        std::string("module t;\n  union packed { logic [7:0] a; logic [7:0] b; "
                    "} v;\n  logic [7:0] w;\n  initial begin\n    v.a = "
                    "8'hA5;\n    w = 8'hA5;\n    $write(\"") +
            spec + "|\", v);\n    $write(\"" + spec +
            "\", w);\n  end\nendmodule\n",
        f);
    size_t bar = out.find('|');
    ASSERT_NE(bar, std::string::npos) << spec;
    EXPECT_EQ(out.substr(0, bar), out.substr(bar + 1)) << spec;
    EXPECT_EQ(f.diag.ErrorCount(), 0u) << spec;
  }
}

TEST(UnpackedAggregateFormat,
     ATwoDimensionalPackedArrayTakesEveryIntegerSpecifierAsItsVector) {
  for (const char* spec : {"%h", "%x", "%d", "%o", "%b", "%c", "%u", "%z"}) {
    SimFixture f;
    std::string out = RunCapture(
        std::string(
            "module t;\n  logic [1:0][3:0] v;\n  logic [7:0] w;\n  initial "
            "begin\n    v = 8'h3C;\n    w = 8'h3C;\n    $write(\"") +
            spec + "|\", v);\n    $write(\"" + spec +
            "\", w);\n  end\nendmodule\n",
        f);
    size_t bar = out.find('|');
    ASSERT_NE(bar, std::string::npos) << spec;
    EXPECT_EQ(out.substr(0, bar), out.substr(bar + 1)) << spec;
    EXPECT_EQ(f.diag.ErrorCount(), 0u) << spec;
  }
}

TEST(UnpackedAggregateFormat,
     AThreeDimensionalPackedArrayTakesEveryIntegerSpecifierAsItsVector) {
  for (const char* spec : {"%h", "%x", "%d", "%o", "%b", "%c", "%u", "%z"}) {
    SimFixture f;
    std::string out = RunCapture(
        std::string(
            "module t;\n  bit [1:0][1:0][3:0] v;\n  bit [15:0] w;\n  initial "
            "begin\n    v = 16'h1234;\n    w = 16'h1234;\n    $write(\"") +
            spec + "|\", v);\n    $write(\"" + spec +
            "\", w);\n  end\nendmodule\n",
        f);
    size_t bar = out.find('|');
    ASSERT_NE(bar, std::string::npos) << spec;
    EXPECT_EQ(out.substr(0, bar), out.substr(bar + 1)) << spec;
    EXPECT_EQ(f.diag.ErrorCount(), 0u) << spec;
  }
}

TEST(UnpackedAggregateFormat,
     ATypedefOfAPackedStructTypedefTakesEveryIntegerSpecifier) {
  for (const char* spec : {"%h", "%x", "%d", "%o", "%b", "%c", "%u", "%z"}) {
    SimFixture f;
    std::string out = RunCapture(
        std::string(
            "module t;\n  typedef struct packed { logic [3:0] h; logic [3:0] "
            "l; } p_t;\n  typedef p_t q_t;\n  q_t v;\n  logic [7:0] w;\n  "
            "initial begin\n    v = 8'h5A;\n    w = 8'h5A;\n    $write(\"") +
            spec + "|\", v);\n    $write(\"" + spec +
            "\", w);\n  end\nendmodule\n",
        f);
    size_t bar = out.find('|');
    ASSERT_NE(bar, std::string::npos) << spec;
    EXPECT_EQ(out.substr(0, bar), out.substr(bar + 1)) << spec;
    EXPECT_EQ(f.diag.ErrorCount(), 0u) << spec;
  }
}

TEST(UnpackedAggregateFormat, AnEnumTakesEveryIntegerSpecifierAsItsBaseValue) {
  for (const char* spec : {"%h", "%x", "%d", "%o", "%b", "%c", "%u", "%z"}) {
    SimFixture f;
    std::string out =
        RunCapture(std::string("module t;\n  enum logic [7:0] {A = 8'h41, B = "
                               "8'h42} v;\n  logic [7:0] w;\n  initial begin\n "
                               "   v = B;\n    w = 8'h42;\n    $write(\"") +
                       spec + "|\", v);\n    $write(\"" + spec +
                       "\", w);\n  end\nendmodule\n",
                   f);
    size_t bar = out.find('|');
    ASSERT_NE(bar, std::string::npos) << spec;
    EXPECT_EQ(out.substr(0, bar), out.substr(bar + 1)) << spec;
    EXPECT_EQ(f.diag.ErrorCount(), 0u) << spec;
  }
}

TEST(UnpackedAggregateFormat,
     APackedStructTakesEveryIntegerSpecifierAsItsVector) {
  for (const char* spec : {"%h", "%x", "%d", "%o", "%b", "%c", "%u", "%z"}) {
    SimFixture f;
    std::string out = RunCapture(
        std::string("module t;\n  struct packed { logic [3:0] h; logic [3:0] "
                    "l; } v;\n  logic [7:0] w;\n  initial begin\n    v = "
                    "8'hC3;\n    w = 8'hC3;\n    $write(\"") +
            spec + "|\", v);\n    $write(\"" + spec +
            "\", w);\n  end\nendmodule\n",
        f);
    size_t bar = out.find('|');
    ASSERT_NE(bar, std::string::npos) << spec;
    EXPECT_EQ(out.substr(0, bar), out.substr(bar + 1)) << spec;
    EXPECT_EQ(f.diag.ErrorCount(), 0u) << spec;
  }
}

TEST(UnpackedAggregateFormat, PercentOOnAnUnpackedStructIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef struct {int a; int b;} s_t;\n"
      "  s_t s = '{1, 2};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $display(\"%o\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 6,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentXOnAnUnpackedStructIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef struct {int a; int b;} s_t;\n"
      "  s_t s = '{1, 2};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $display(\"%x\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 6,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentCOnAnUnpackedStructIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef struct {int a; int b;} s_t;\n"
      "  s_t s = '{1, 2};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $display(\"%c\", s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 6,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentDOnAnUnpackedUnionIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef union {int a; int b;} u_t;\n"
      "  u_t u;\n"
      "  initial begin\n"
      "    #1;\n"
      "    $display(\"%d\", u);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 6,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentHOnAnUnpackedUnionIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef union {int a; int b;} u_t;\n"
      "  u_t u;\n"
      "  initial begin\n"
      "    #1;\n"
      "    $display(\"%h\", u);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 6,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentUOnAnUnpackedUnionIsAccepted) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef union {int a; int b;} u_t;\n"
      "  u_t u;\n"
      "  initial begin\n"
      "    #1;\n"
      "    $write(\"%u\", u);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(UnpackedAggregateFormat, PercentZOnAnUnpackedUnionIsAccepted) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef union {int a; int b;} u_t;\n"
      "  u_t u;\n"
      "  initial begin\n"
      "    #1;\n"
      "    $write(\"%z\", u);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(UnpackedAggregateFormat, PercentUOnAFixedArrayIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  int v[2] = '{1, 2};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $write(\"%u\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 5,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentZOnAQueueIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  int v[$] = {1, 2};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $write(\"%z\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 5,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentUOnADynamicArrayIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  int v[] = '{1, 2};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $write(\"%u\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 5,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentZOnADynamicArrayIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  int v[] = '{1, 2};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $write(\"%z\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 5,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentUOnAnAssociativeArrayIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  int v[int] = '{1:2};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $write(\"%u\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 5,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, PercentZOnAnAssociativeArrayIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  int v[int] = '{1:2};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $write(\"%z\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an integer format specifier cannot be applied", 5,
                            "21.2.1.1"));
}

TEST(UnpackedAggregateFormat, ABareAssociativeArrayOfBytePrintsInIndexOrder) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  byte v[int];\n"
                       "  initial begin\n"
                       "    v[2] = \"b\";\n"
                       "    v[1] = \"a\";\n"
                       "    $display(v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "ab\n");
}

TEST(UnpackedAggregateFormat, ABareUnpackedUnionIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef union {int a; int b;} u_t;\n"
      "  u_t u;\n"
      "  initial begin\n"
      "    #1;\n"
      "    $display(u);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unformatted unpacked argument", 6, "21.2.1.1"));
}

TEST(UnpackedAggregateFormat,
     UnformattedSpecifiersWriteTheMembersOfAStructInDeclarationOrder) {
  SimFixture f;
  const std::string kOut = RunCapture(
      "module t;\n"
      "  struct {logic [3:0] a; int b;} s = '{4'b1x0z, 5};\n"
      "  initial $write(\"%u%z\", s, s);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(kOut, std::string("\x08\0\0\0"
                              "\x05\0\0\0"
                              "\x0c\0\0\0\x05\0\0\0"
                              "\x05\0\0\0\0\0\0\0",
                              24));
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(UnpackedAggregateFormat, AnArrayOfByteArraysIsNoArrayOfByte) {
  for (const char* declaration :
       {"byte v [2][2] = '{'{8'h61, 8'h62}, '{8'h63, 8'h64}};",
        "byte v [$][$] = '{'{8'h61}, '{8'h62}};",
        "byte v [2][$] = '{'{8'h61}, '{8'h62}};",
        "byte v [][2] = '{'{8'h61, 8'h62}};",
        "typedef byte row_t [2]; row_t v [2] = '{'{1, 2}, '{3, 4}};",
        "typedef byte row_t [2]; row_t v [$] = '{'{8'h61, 8'h62}};",
        "byte v [int][2] = '{1:'{8'h61, 8'h62}};",
        "byte v [int][$] = '{1:'{8'h61, 8'h62}};",
        "byte v [int][int] = '{1:'{2:8'h61}};"}) {
    SimFixture f;
    const std::string kOut =
        RunCapture(std::string("module t;\n  ") + declaration +
                       "\n  initial begin\n"
                       "    #1;\n"
                       "    $display(v);\n"
                       "    $display(\"%s\", v);\n"
                       "  end\n"
                       "endmodule\n",
                   f);
    EXPECT_EQ(kOut, "\n\n") << declaration;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "unformatted unpacked argument", 5, "21.2.1.1"))
        << declaration;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "a string format specifier applied to an "
                              "unpacked array requires elements of type byte",
                              6, "21.2.1.7"))
        << declaration;
  }
}

TEST(UnpackedAggregateFormat, AnArrayOfByteIsPrintedWithAndWithoutAFormat) {
  for (const char* declaration :
       {"byte v [2] = '{8'h61, 8'h62};", "byte v [1:0] = '{8'h61, 8'h62};",
        "byte v [$] = '{8'h61, 8'h62};", "byte v [] = '{8'h61, 8'h62};"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string("module t;\n  ") + declaration +
                             "\n  initial begin\n"
                             "    #1;\n"
                             "    $display(v);\n"
                             "    $display(\"%s\", v);\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "ab\nab\n")
        << declaration;
    EXPECT_TRUE(f.diag.Diagnostics().empty()) << declaration;
  }
}

TEST(UnpackedAggregateFormat, AnAssociativeArrayOfByteReadsInItsIndexOrder) {
  for (const char* declaration :
       {"byte v [int] = '{1:8'h62, -1:8'h61, 2:8'h63};",
        "byte v [byte unsigned] = '{200:8'h63, 5:8'h61, 100:8'h62};",
        "byte v [string] = '{\"b\":8'h62, \"ab\":8'h61, \"c\":8'h63};",
        "byte signed v [int] = '{2:8'h62, 1:8'h61, 3:8'h63};",
        "typedef byte b_t; b_t v [int] = '{2:8'h62, 1:8'h61, 3:8'h63};",
        "typedef byte m_t [int]; m_t v = '{2:8'h62, 1:8'h61, 3:8'h63};"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string("module t;\n  ") + declaration +
                             "\n  initial begin\n"
                             "    #1;\n"
                             "    $display(v);\n"
                             "    $display(\"[%s] [%5s]\", v, v);\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "abc\n[abc] [  abc]\n")
        << declaration;
    EXPECT_TRUE(f.diag.Diagnostics().empty()) << declaration;
  }
}

TEST(UnpackedAggregateFormat, AnAssociativeArrayOfByteIsTextWhereverDeclared) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  byte pv [int] = '{2:8'h62, 1:8'h61};\n"
                       "endpackage\n"
                       "module t;\n"
                       "  import pk::*;\n"
                       "  byte w [*];\n"
                       "  byte e [int];\n"
                       "  byte m [int] = '{4:8'h68, 3:8'h67};\n"
                       "  function automatic void show(byte x [int]);\n"
                       "    byte v [int] = '{1:8'h6a, 0:8'h69};\n"
                       "    $display(x);\n"
                       "    $display(\"%s\", v);\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    static byte s [int] = '{1:8'h64, 0:8'h63};\n"
                       "    automatic byte a [int] = '{1:8'h66, 0:8'h65};\n"
                       "    #1;\n"
                       "    w[64'h1_0000_0000] = 8'h6c;\n"
                       "    w[7] = 8'h6b;\n"
                       "    $display(pv);\n"
                       "    $display(\"%s%s%s[%s]\", s, a, w, e);\n"
                       "    show(m);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "ab\ncdefkl[]\ngh\nij\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(UnpackedAggregateFormat, AnAssociativeArrayOfAnotherTypeIsReported) {
  for (const char* declaration :
       {"int v [int] = '{1:65};", "bit [7:0] v [int] = '{1:65};",
        "logic [7:0] v [int] = '{1:65};", "string v [int] = '{1:\"A\"};",
        "real v [int] = '{1:65.0};",
        "typedef enum byte {A = 65} e_t; e_t v [int] = '{1:A};",
        "typedef struct packed {byte b;} s_t; s_t v [int] = '{1:'{65}};"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string("module t;\n  ") + declaration +
                             "\n  initial begin\n"
                             "    #1;\n"
                             "    $display(v);\n"
                             "    $display(\"%s\", v);\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "\n\n")
        << declaration;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "unformatted unpacked argument", 5, "21.2.1.1"))
        << declaration;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "a string format specifier applied to an "
                              "unpacked array requires elements of type byte",
                              6, "21.2.1.7"))
        << declaration;
  }
}

TEST(FormattedArguments, AnIndexIsWorkedOutOncePerArgument) {
  struct Case {
    const char* statements;
    const char* shown;
  };
  for (const Case& c :
       {Case{.statements = "$display(\"%0d\", a[i++]);", .shown = "11\n0 2\n"},
        Case{.statements = "$display(\"%0d\", a[f(1)]);", .shown = "11\n1 1\n"},
        Case{.statements = "$display(\"%p\", m[i++]);",
             .shown = "'{3, 4}\n0 2\n"},
        Case{.statements = "$display(\"%0d\", m[f(2)][f(1)]);",
             .shown = "6\n2 1\n"},
        Case{.statements = "$display(\"%p\", a[i++ +: 2]);",
             .shown = "'{11, 12}\n0 2\n"},
        Case{.statements = "$display(\"%p\", q[i++ : 2]);",
             .shown = "'{21, 22}\n0 2\n"},
        Case{.statements = "$display(\"%0d\", q[$]);", .shown = "23\n0 1\n"},
        Case{.statements = "$write(\"%0d\\n\", a[i++]);", .shown = "11\n0 2\n"},
        Case{.statements = "$display(\"%s\", $sformatf(\"%0d\", a[i++]));",
             .shown = "11\n0 2\n"},
        Case{.statements = "$swrite(s, \"%0d\", a[i++]); $display(s);",
             .shown = "11\n0 2\n"}}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string("module t;\n"
                                     "  int a [4] = '{10, 11, 12, 13};\n"
                                     "  int m [3][2] = '{'{1, 2}, '{3, 4}, "
                                     "'{5, 6}};\n"
                                     "  int q [$] = {20, 21, 22, 23};\n"
                                     "  int calls = 0, i = 1;\n"
                                     "  string s;\n"
                                     "  function automatic int f(int n);\n"
                                     "    calls++;\n"
                                     "    return n;\n"
                                     "  endfunction\n"
                                     "  initial begin\n"
                                     "    ") +
                             c.statements +
                             "\n    $display(\"%0d %0d\", calls, i);\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              c.shown)
        << c.statements;
    EXPECT_TRUE(f.diag.Diagnostics().empty()) << c.statements;
  }
}

}  // namespace
