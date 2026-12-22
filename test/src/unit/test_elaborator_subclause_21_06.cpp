#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string PlusargsIn(const std::string& call) {
  return "module t;\n"
         "  int v, u; real r; wire [7:0] w; string s;\n"
         "  initial v = " +
         call +
         ";\n"
         "endmodule\n";
}

void ExpectReported(const std::string& call, const char* message) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(PlusargsIn(call), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 3, "21.6")) << call;
}

void ExpectAccepted(const std::string& call) {
  ElabFixture f;
  Elaborate(PlusargsIn(call), f);
  EXPECT_FALSE(f.has_errors) << call;
}

struct Operand {
  const char* declarations;
  const char* text;
};

std::string DesignWith(const Operand& operand, const std::string& before,
                       const std::string& after) {
  return std::string(
             "interface I; endinterface "
             "module child; wire [7:0] n; logic [7:0] q; endmodule module t;\n"
             "  int v, u; ") +
         operand.declarations + "\n  initial v = " + before + operand.text +
         after + ";\nendmodule\n";
}

void ExpectReportedIn(const std::string& source, const std::string& message) {
  ElabFixture f;
  Elaborate(source, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 3, "21.6"))
      << source;
}

void ExpectAcceptedIn(const std::string& source) {
  ElabFixture f;
  Elaborate(source, f);
  EXPECT_FALSE(f.has_errors) << source;
}

constexpr Operand kOperandsWithoutText[] = {
    {"event e;", "e"},
    {"chandle h;", "h"},
    {"virtual I b;", "b"},
    {"class C; endclass C c;", "c"},
    {"byte a [4];", "a"},
    {"int q [$];", "q"},
    {"struct { int a; } p;", "p"},
    {"union { int a; int b; } n;", "n"},
    {"real d [2];", "d[0]"},
    {"", "1.5"},
    {"", "$itor(u)"},
};

constexpr Operand kOperandsWithText[] = {
    {"struct packed { logic [15:0] a; } p;", "p"},
    {"enum { FIRST, SECOND } k;", "k"},
    {"string n [2];", "n[0]"},
    {"parameter P = \"A=%d\";", "P"},
    {"logic [63:0] g;", "g[31:0]"},
    {"", "{\"A=\", \"%d\"}"},
    {"function string f(); return \"A=%d\"; endfunction", "f()"},
};

constexpr const char* kTestShape = "$test$plusargs takes one search string";
constexpr const char* kValueShape =
    "$value$plusargs takes a user string and a variable";
constexpr const char* kValueDestination =
    "the second argument of $value$plusargs must be a variable";
constexpr const char* kTestOperand =
    "the search string of $test$plusargs must be a string or an integral "
    "value";
constexpr const char* kValueOperand =
    "the user string of $value$plusargs must be a string or an integral value";
constexpr const char* kOneFormat =
    "the user string of $value$plusargs must name exactly one format";

TEST(TestPlusargsArgumentList, NoArgumentIsReported) {
  ExpectReported("$test$plusargs()", kTestShape);
}

TEST(TestPlusargsArgumentList, TwoArgumentsAreReported) {
  ExpectReported("$test$plusargs(\"A\", \"B\")", kTestShape);
}

TEST(TestPlusargsArgumentList, ARealSearchStringIsReported) {
  ExpectReported("$test$plusargs(r)", kTestOperand);
}

TEST(TestPlusargsArgumentList, ASearchStringOfAnotherTypeIsReported) {
  for (const Operand& operand : kOperandsWithoutText)
    ExpectReportedIn(DesignWith(operand, "$test$plusargs(", ")"), kTestOperand);
}

TEST(TestPlusargsArgumentList, EveryIntegralOrStringSearchStringIsAccepted) {
  for (const Operand& operand : kOperandsWithText)
    ExpectAcceptedIn(DesignWith(operand, "$test$plusargs(", ")"));
}

TEST(TestPlusargsArgumentList, StringAndIntegralSearchStringsAreAccepted) {
  for (const char* call :
       {"$test$plusargs(\"A\")", "$test$plusargs(s)", "$test$plusargs(u)"}) {
    ExpectAccepted(call);
  }
}

TEST(ValuePlusargsArgumentList, OneArgumentIsReported) {
  ExpectReported("$value$plusargs(\"N=%d\")", kValueShape);
}

TEST(ValuePlusargsArgumentList, ThreeArgumentsAreReported) {
  ExpectReported("$value$plusargs(\"N=%d\", u, u)", kValueShape);
}

TEST(ValuePlusargsArgumentList, ALiteralDestinationIsReported) {
  ExpectReported("$value$plusargs(\"N=%d\", 5)", kValueDestination);
}

TEST(ValuePlusargsArgumentList, ANetDestinationIsReported) {
  ExpectReported("$value$plusargs(\"N=%d\", w)", kValueDestination);
}

TEST(ValuePlusargsArgumentList, ARealUserStringIsReported) {
  ExpectReported("$value$plusargs(r, u)", kValueOperand);
}

TEST(ValuePlusargsArgumentList, AUserStringWithNoFormatIsReported) {
  ExpectReported("$value$plusargs(\"A\", u)", kOneFormat);
}

TEST(ValuePlusargsArgumentList, AUserStringWithTwoFormatsIsReported) {
  ExpectReported("$value$plusargs(\"A=%d%d\", u)", kOneFormat);
}

TEST(ValuePlusargsArgumentList, AnEmptyUserStringArgumentIsReported) {
  ExpectReported("$value$plusargs(, u)", kValueShape);
}

TEST(ValuePlusargsArgumentList, AUserStringOfAnotherTypeIsReported) {
  for (const Operand& operand : kOperandsWithoutText) {
    ExpectReportedIn(DesignWith(operand, "$value$plusargs(", ", u)"),
                     kValueOperand);
  }
}

TEST(ValuePlusargsArgumentList, EveryIntegralOrStringUserStringIsAccepted) {
  for (const Operand& operand : kOperandsWithText)
    ExpectAcceptedIn(DesignWith(operand, "$value$plusargs(", ", u)"));
}

TEST(ValuePlusargsArgumentList, ANetIsReportedHoweverItIsNamed) {
  for (const Operand& net :
       {Operand{"wire [7:0] n;", "n[3:0]"},
        Operand{"wire [7:0] n [2];", "n[1]"},
        Operand{"wire struct packed { logic [3:0] a; } n;", "n.a"},
        Operand{"child c();", "c.n"}}) {
    ExpectReportedIn(DesignWith(net, "$value$plusargs(\"N=%d\", ", ")"),
                     kValueDestination);
  }
}

TEST(ValuePlusargsArgumentList, ANetOfAPortAGenerateBlockOrAPackageIsReported) {
  for (const char* source :
       {"module t(inout wire [7:0] n);\n  int v;\n"
        "  initial v = $value$plusargs(\"N=%d\", n);\nendmodule\n",
        "module t;\n  if (1) begin : g wire [7:0] n; int v;\n"
        "  initial v = $value$plusargs(\"N=%d\", n);\n  end\nendmodule\n",
        "package p; wire [7:0] n;\n  function int f();\n"
        "    return $value$plusargs(\"N=%d\", n);\n"
        "  endfunction\nendpackage\nmodule t;\nendmodule\n"}) {
    ExpectReportedIn(source, kValueDestination);
  }
}

TEST(ValuePlusargsArgumentList, AVariableIsAcceptedHoweverItIsNamed) {
  for (const Operand& variable :
       {Operand{"logic [7:0] n;", "n[3:0]"},
        Operand{"logic [7:0] n [2];", "n[1]"},
        Operand{"struct packed { logic [3:0] a; } n;", "n.a"},
        Operand{"child c();", "c.q"}}) {
    ExpectAcceptedIn(DesignWith(variable, "$value$plusargs(\"N=%d\", ", ")"));
  }
  for (const char* source :
       {"module t(output logic [7:0] n);\n  int v;\n"
        "  initial v = $value$plusargs(\"N=%d\", n);\nendmodule\n",
        "module t;\n  if (1) begin : g logic [7:0] n; int v;\n"
        "  initial v = $value$plusargs(\"N=%d\", n);\n  end\nendmodule\n"}) {
    ExpectAcceptedIn(source);
  }
}

TEST(ValuePlusargsArgumentList, AFormatOutsideTheListIsReported) {
  for (const char* format : {"%c", "%t", "%v", "%u", "%z", "%m", "%p", "%5d",
                             "%05d", "%0", "%%", "%"}) {
    ExpectReportedIn(
        DesignWith({"", ""},
                   std::string("$value$plusargs(\"A=") + format + "\", u", ")"),
        std::string("$value$plusargs: ") + format +
            " is not one of the conversions a user string may name");
  }
}

TEST(ValuePlusargsArgumentList, TextAfterTheFormatIsReported) {
  ExpectReported("$value$plusargs(\"A=%d;\", u)",
                 "the user string of $value$plusargs must end with its format");
}

TEST(ValuePlusargsArgumentList, AFormatNeedsNoTextBeforeItAndMayBeEscaped) {
  for (const char* call :
       {"$value$plusargs(\"%s\", s)", "$value$plusargs(\"A\\045d\", u)",
        "$value$plusargs(\"\"\"A=%0h\"\"\", u)"}) {
    ExpectAccepted(call);
  }
}

TEST(ValuePlusargsArgumentList, EveryAllowedFormIsAccepted) {
  for (const char* call :
       {"$value$plusargs(\"N=%d\", u)", "$value$plusargs(s, u)",
        "$value$plusargs(u, s)", "$value$plusargs(\"R=%f\", r)",
        "$value$plusargs(\"N=%0D\", u)"}) {
    ExpectAccepted(call);
  }
}

}  // namespace
