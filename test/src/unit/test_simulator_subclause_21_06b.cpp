#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct Conversion {
  const char* spec;
  const char* text;
  const char* decl;
  const char* show;
  const char* expected;
};

std::string Convert(const std::string& spec, const Conversion& c,
                    SimFixture& f) {
  f.ctx.AddPlusArg(std::string("V=") + c.text);
  return RunCapture(std::string("module t;\n  ") + c.decl +
                        " v;\n"
                        "  initial if ($value$plusargs(\"V=" +
                        spec + "\", v)) $display(\"" + c.show +
                        "\", v);\n"
                        "endmodule\n",
                    f);
}

constexpr Conversion kEveryConversion[] = {
    {"d", "12", "int", "%0d", "12\n"},
    {"o", "17", "int", "%0d", "15\n"},
    {"h", "1f", "int", "%0d", "31\n"},
    {"x", "1f", "int", "%0d", "31\n"},
    {"b", "101", "int", "%0d", "5\n"},
    {"e", "2.5e1", "real", "%0.1f", "25.0\n"},
    {"f", "1.25", "real", "%0.2f", "1.25\n"},
    {"g", "1.5", "real", "%0.1f", "1.5\n"},
    {"s", "ab", "string", "%s", "ab\n"},
};

TEST(ValuePlusargsSpellings, UppercaseFormsConvertLikeLowercase) {
  for (const Conversion& c : kEveryConversion) {
    SimFixture f;
    std::string spec = "%";
    spec += static_cast<char>(c.spec[0] - 'a' + 'A');
    EXPECT_EQ(Convert(spec, c, f), c.expected) << spec;
    EXPECT_FALSE(f.diag.HasErrors()) << spec;
  }
}

TEST(ValuePlusargsSpellings, LeadingZeroFormsConvertLikeTheBareForm) {
  for (const Conversion& c : kEveryConversion) {
    for (bool upper : {false, true}) {
      SimFixture f;
      std::string spec = "%0";
      spec += upper ? static_cast<char>(c.spec[0] - 'a' + 'A') : c.spec[0];
      EXPECT_EQ(Convert(spec, c, f), c.expected) << spec;
      EXPECT_FALSE(f.diag.HasErrors()) << spec;
    }
  }
}

TEST(ValuePlusargsSpellings, AConversionOutsideTheSetIsReported) {
  for (const char* spec : {"%c", "%t", "%v", "%u", "%z", "%m"}) {
    SimFixture f;
    f.ctx.AddPlusArg("CH=a");
    f.ctx.AddPlusArg("N=7");
    std::string out =
        RunCapture(std::string("module t;\n"
                               "  logic [7:0] ch = 8'h11;\n"
                               "  int n; string user = \"CH=") +
                       spec +
                       "\";\n"
                       "  initial begin\n"
                       "    void'($value$plusargs(user, ch));\n"
                       "    void'($value$plusargs(\"N=%d\", n));\n"
                       "    $display(\"%h %0d\", ch, n);\n"
                       "  end\n"
                       "endmodule\n",
                   f);
    EXPECT_EQ(out, "11 7\n") << spec;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              std::string("$value$plusargs: ") + spec +
                                  " is not one of the conversions a user "
                                  "string may name",
                              5, "21.6"))
        << spec;
  }
}

TEST(ValuePlusargsSpellings, ARunTimeUserStringOfAnotherFormStoresNothing) {
  struct UserString {
    const char* text;
    const char* message;
  };
  for (const UserString& user :
       {UserString{"N=",
                   "the user string of $value$plusargs must name exactly one "
                   "format"},
        UserString{"N=%d%d",
                   "the user string of $value$plusargs must name exactly one "
                   "format"},
        UserString{"N=%d;",
                   "the user string of $value$plusargs must end with its "
                   "format"}}) {
    SimFixture f;
    f.ctx.AddPlusArg("N=7");
    std::string out = RunCapture(std::string("module t;\n"
                                             "  int n = 3, found = 9;\n"
                                             "  string user = \"") +
                                     user.text +
                                     "\";\n"
                                     "  initial begin\n"
                                     "    found = $value$plusargs(user, n);\n"
                                     "    $display(\"%0d %0d\", found, n);\n"
                                     "  end\n"
                                     "endmodule\n",
                                 f);
    EXPECT_EQ(out, "0 3\n") << user.text;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), user.message, 5, "21.6"))
        << user.text;
  }
}

TEST(PlusargsStringLiterals, EscapesStandForTheirCharacters) {
  SimFixture f;
  f.ctx.AddPlusArg("AB");
  f.ctx.AddPlusArg("N=7");
  std::string out = RunCapture(
      "module t;\n"
      "  int n, a, b, c;\n"
      "  initial begin\n"
      "    a = $test$plusargs(\"\\x41B\");\n"
      "    b = $test$plusargs(\"\"\"AB\"\"\");\n"
      "    c = $value$plusargs(\"N\\075%d\", n);\n"
      "    $display(\"%0d %0d %0d %0d\", a, b, c, n);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1 1 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ValuePlusargsIllegalCharacters, TextThatIsNoRealNumberWritesTheRealOfBx) {
  for (const char* text : {"inf", "nan", "0x10", " 1.5", "1.5 ", "."}) {
    SimFixture f;
    EXPECT_EQ(Convert("%f", {"f", text, "real", "%0.1f", ""}, f), "0.0\n")
        << text;
  }
}

TEST(ValuePlusargsIllegalCharacters, EveryFormOfARealNumberIsRead) {
  for (const Conversion& c :
       {Conversion{"f", "1.5", "real", "%0.1f", "1.5\n"},
        Conversion{"f", "-2", "real", "%0.1f", "-2.0\n"},
        Conversion{"f", ".5", "real", "%0.1f", "0.5\n"},
        Conversion{"f", "5.", "real", "%0.1f", "5.0\n"},
        Conversion{"f", "1e3", "real", "%0.1f", "1000.0\n"}}) {
    SimFixture f;
    EXPECT_EQ(Convert("%f", c, f), c.expected) << c.text;
  }
}

TEST(ValuePlusargsIllegalCharacters, DecimalWritesAllXOrAllZ) {
  for (const Conversion& c :
       {Conversion{"d", "12a", "logic [7:0]", "%b", "xxxxxxxx\n"},
        Conversion{"d", " 5", "logic [7:0]", "%b", "xxxxxxxx\n"},
        Conversion{"d", "-", "logic [7:0]", "%b", "xxxxxxxx\n"},
        Conversion{"d", "_5", "logic [7:0]", "%b", "xxxxxxxx\n"},
        Conversion{"d", "xx", "logic [7:0]", "%b", "xxxxxxxx\n"},
        Conversion{"d", "X", "logic [7:0]", "%b", "xxxxxxxx\n"},
        Conversion{"d", "z", "logic [7:0]", "%b", "zzzzzzzz\n"},
        Conversion{"d", "?", "logic [7:0]", "%b", "zzzzzzzz\n"}}) {
    SimFixture f;
    EXPECT_EQ(Convert("%d", c, f), c.expected) << c.text;
  }
}

TEST(ValuePlusargsIllegalCharacters, HexAndOctalWriteAllX) {
  for (const Conversion& c :
       {Conversion{"h", "1g", "logic [7:0]", "%b", "xxxxxxxx\n"},
        Conversion{"x", "1g", "logic [7:0]", "%b", "xxxxxxxx\n"},
        Conversion{"o", "19", "logic [7:0]", "%b", "xxxxxxxx\n"}}) {
    SimFixture f;
    EXPECT_EQ(Convert(std::string("%") + c.spec, c, f), c.expected) << c.spec;
  }
}

TEST(ValuePlusargsIllegalCharacters, RealConversionsWriteTheRealOfBx) {
  for (const char* spec : {"%f", "%e", "%g"}) {
    SimFixture f;
    f.ctx.AddPlusArg("R=abc");
    std::string out =
        RunCapture(std::string("module t;\n"
                               "  real r = 7.5;\n"
                               "  initial if ($value$plusargs(\"R=") +
                       spec +
                       "\", r)) $display(\"%0.1f\", r);\n"
                       "endmodule\n",
                   f);
    EXPECT_EQ(out, "0.0\n") << spec;
  }
}

TEST(ValuePlusargsSizing, StringRemainderKeepsItsRightmostCharacters) {
  SimFixture f;
  EXPECT_EQ(Convert("%s", {"s", "abcd", "logic [15:0]", "%h", "6364\n"}, f),
            "6364\n");
}

TEST(ValuePlusargsSizing, NegativeValueFillsAVectorWiderThan32Bits) {
  SimFixture f;
  EXPECT_EQ(Convert("%d", {"d", "-1", "logic [63:0]", "%h", ""}, f),
            "ffffffffffffffff\n");
}

TEST(ValuePlusargsSizing, DecimalFillsAVectorWiderThan64Bits) {
  for (const Conversion& c :
       {Conversion{"d", "18446744073709551617", "logic [127:0]", "%h",
                   "00000000000000010000000000000001\n"},
        Conversion{"d", "-1", "logic [127:0]", "%h",
                   "ffffffffffffffffffffffffffffffff\n"},
        Conversion{"d", "-2", "logic [99:0]", "%h",
                   "ffffffffffffffffffffffffe\n"}}) {
    SimFixture f;
    EXPECT_EQ(Convert("%d", c, f), c.expected) << c.text << " " << c.decl;
  }
}

TEST(ValuePlusargsSizing, AStringVariableTakesTheLengthOfTheNumber) {
  for (const Conversion& c :
       {Conversion{"d", "16706", "string", "[%s]", "[AB]\n"},
        Conversion{"h", "414243", "string", "[%s]", "[ABC]\n"},
        Conversion{"b", "1000001", "string", "[%s]", "[A]\n"},
        Conversion{"h", "4g", "string", "[%s]", "[]\n"},
        Conversion{"d", "", "string", "[%s]", "[]\n"}}) {
    SimFixture f;
    EXPECT_EQ(Convert(std::string("%") + c.spec, c, f), c.expected) << c.text;
  }
}

TEST(ValuePlusargsEmptyRemainder, RealConversionsStoreZero) {
  for (const char* spec : {"%f", "%e", "%g"}) {
    SimFixture f;
    f.ctx.AddPlusArg("R=");
    std::string out =
        RunCapture(std::string("module t;\n"
                               "  real r = 7.5;\n"
                               "  initial if ($value$plusargs(\"R=") +
                       spec +
                       "\", r)) $display(\"%0.1f\", r);\n"
                       "endmodule\n",
                   f);
    EXPECT_EQ(out, "0.0\n") << spec;
  }
}

TEST(ValuePlusargsEmptyRemainder, StringConversionIntoAVectorStoresZero) {
  SimFixture f;
  f.ctx.AddPlusArg("S=");
  std::string out = RunCapture(
      "module t;\n"
      "  logic [63:0] v = '1;\n"
      "  initial if ($value$plusargs(\"S=%s\", v)) $display(\"%h\", v);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0000000000000000\n");
}

TEST(ValuePlusargsDestinations, RealConversionRoundsIntoAnInt) {
  SimFixture f;
  EXPECT_EQ(Convert("%f", {"f", "2.75", "int", "%0d", ""}, f), "3\n");
}

TEST(ValuePlusargsDestinations, IntegerConversionIntoAReal) {
  SimFixture f;
  EXPECT_EQ(Convert("%d", {"d", "3", "real", "%0.1f", ""}, f), "3.0\n");
}

TEST(ValuePlusargsDestinations, ClassPropertiesInAMethodAndThroughAHandle) {
  SimFixture f;
  f.ctx.AddPlusArg("N=41");
  f.ctx.AddPlusArg("S=hi");
  std::string out = RunCapture(
      "class C;\n"
      "  int n;\n"
      "  string s;\n"
      "  function void get();\n"
      "    void'($value$plusargs(\"N=%d\", n));\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  initial begin\n"
      "    automatic C c = new;\n"
      "    c.get();\n"
      "    void'($value$plusargs(\"S=%s\", c.s));\n"
      "    $display(\"%0d %s\", c.n, c.s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "41 hi\n");
}

TEST(ValuePlusargsDestinations, UnknownDigitsBecomeZeroInATwoStateVariable) {
  SimFixture f;
  EXPECT_EQ(Convert("%b", {"b", "1x1z", "bit [3:0]", "%b", ""}, f), "1010\n");
}

TEST(ValuePlusargsDestinations, PartsOfVariablesTakeTheValue) {
  SimFixture f;
  f.ctx.AddPlusArg("N=5");
  f.ctx.AddPlusArg("S=abc");
  std::string out = RunCapture(
      "class C;\n"
      "  static int count;\n"
      "endclass\n"
      "module t;\n"
      "  int a [3];\n"
      "  int i = 1;\n"
      "  string names [2];\n"
      "  struct packed { logic [3:0] hi; logic [3:0] lo; } p = 8'hff;\n"
      "  struct { int k; string s; } u;\n"
      "  logic [11:0] v = 12'hfff;\n"
      "  initial begin\n"
      "    void'($value$plusargs(\"N=%d\", a[i++]));\n"
      "    void'($value$plusargs(\"N=%d\", p.hi));\n"
      "    void'($value$plusargs(\"N=%d\", u.k));\n"
      "    void'($value$plusargs(\"N=%d\", v[7:4]));\n"
      "    void'($value$plusargs(\"N=%d\", C::count));\n"
      "    void'($value$plusargs(\"S=%s\", names[1]));\n"
      "    void'($value$plusargs(\"S=%s\", u.s));\n"
      "    $display(\"%0d %0d %h %0d %h %0d\", a[1], i, p, u.k, v,\n"
      "             C::count);\n"
      "    $display(\"[%s] [%s]\", names[1], u.s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5 2 5f 5 f5f 5\n[abc] [abc]\n");
}

TEST(ValuePlusargsUserStringSim, ParameterConstantUserStringConverts) {
  SimFixture f;
  f.ctx.AddPlusArg("N=9");
  std::string out = RunCapture(
      "module t;\n"
      "  parameter P = \"N=%d\";\n"
      "  int v;\n"
      "  initial if ($value$plusargs(P, v)) $display(\"%0d\", v);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "9\n");
}

}  // namespace
