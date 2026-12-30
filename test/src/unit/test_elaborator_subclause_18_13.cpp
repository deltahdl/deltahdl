#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string InInitial(const std::string& stmt) {
  return "class C;\n"
         "  rand bit [3:0] x;\n"
         "endclass\n"
         "module m;\n"
         "  C o = new;\n"
         "  mailbox mb = new;\n"
         "  int unsigned u;\n"
         "  int k;\n"
         "  string s;\n"
         "  initial begin\n"
         "    " +
         stmt +
         "\n"
         "  end\n"
         "endmodule\n";
}

void ExpectReport(const std::string& stmt, const std::string& msg,
                  const char* subclause) {
  ElabFixture f;
  ElaborateSrc(InInitial(stmt), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), msg, 11, subclause)) << stmt;
}

void ExpectNoReportOnTheCall(const std::string& stmt) {
  ElabFixture f;
  ElaborateSrc(InInitial(stmt), f);
  for (const auto& d : f.diag.Diagnostics()) {
    EXPECT_NE(d.loc.line, uint32_t{11}) << stmt << ": " << d.message;
  }
}

TEST(RandomNumberCallForms, UrandomWithEmptyParenthesesOrOneSeedIsAccepted) {
  ExpectNoReportOnTheCall("u = $urandom();");
  ExpectNoReportOnTheCall("u = $urandom(5);");
}

TEST(RandomNumberCallForms, DISABLED_UrandomWithTwoArgumentsIsRejected) {
  ExpectReport("u = $urandom(1, 2);",
               "$urandom takes at most 1 argument; 2 given", "18.13.1");
}

TEST(RandomNumberCallForms, UrandomRangeWithOneOrTwoArgumentsIsAccepted) {
  ExpectNoReportOnTheCall("u = $urandom_range(7);");
  ExpectNoReportOnTheCall("u = $urandom_range(7, 1);");
}

TEST(RandomNumberCallForms, DISABLED_UrandomRangeWithNoArgumentsIsRejected) {
  ExpectReport("u = $urandom_range();",
               "$urandom_range takes at least 1 argument; 0 given", "18.13.2");
}

TEST(RandomNumberCallForms, DISABLED_UrandomRangeWithThreeArgumentsIsRejected) {
  ExpectReport("u = $urandom_range(1, 2, 3);",
               "$urandom_range takes at most 2 arguments; 3 given", "18.13.2");
}

TEST(RandomNumberCallForms, SrandomWithOneSeedIsAccepted) {
  ExpectNoReportOnTheCall("o.srandom(3);");
  ExpectNoReportOnTheCall("mb.srandom(3);");
}

TEST(RandomNumberCallForms, SrandomWithTwoSeedsOnAStdHandleIsRejected) {
  ExpectReport("mb.srandom(1, 2);",
               "method 'srandom' of class 'mailbox' takes at most 1 argument; "
               "2 given",
               "18.13.3");
}

TEST(RandomNumberCallForms, SrandomWithNoSeedOnAUserHandleIsRejected) {
  ExpectReport("o.srandom();",
               "method 'srandom' of class 'C' takes at least 1 argument; 0 "
               "given",
               "18.13.3");
}

TEST(RandomNumberCallForms, SrandomWithTwoSeedsOnAUserHandleIsRejected) {
  ExpectReport("o.srandom(1, 2);",
               "method 'srandom' of class 'C' takes at most 1 argument; 2 "
               "given",
               "18.13.3");
}

TEST(RandomNumberCallForms,
     DISABLED_SrandomUsedAsAValueOnAUserHandleIsRejected) {
  ExpectReport("k = o.srandom(1);",
               "srandom() is a void function and yields no value", "18.13.3");
}

TEST(RandomNumberCallForms,
     DISABLED_SrandomUsedAsAValueOnAStdHandleIsRejected) {
  ExpectReport("k = mb.srandom(1);",
               "srandom() is a void function and yields no value", "18.13.3");
}

TEST(RandomNumberCallForms, GetRandstateWithNoActualIsAccepted) {
  ExpectNoReportOnTheCall("s = o.get_randstate();");
  ExpectNoReportOnTheCall("s = mb.get_randstate();");
}

TEST(RandomNumberCallForms, GetRandstateWithAnActualOnAStdHandleIsRejected) {
  ExpectReport("s = mb.get_randstate(1);",
               "method 'get_randstate' of class 'mailbox' takes at most 0 "
               "arguments; 1 given",
               "18.13.4");
}

TEST(RandomNumberCallForms, GetRandstateWithAnActualOnAUserHandleIsRejected) {
  ExpectReport("s = o.get_randstate(1);",
               "method 'get_randstate' of class 'C' takes at most 0 "
               "arguments; 1 given",
               "18.13.4");
}

TEST(RandomNumberCallForms, SetRandstateWithOneStringIsAccepted) {
  ExpectNoReportOnTheCall("o.set_randstate(s);");
  ExpectNoReportOnTheCall("mb.set_randstate(s);");
}

TEST(RandomNumberCallForms, SetRandstateWithNoActualOnAStdHandleIsRejected) {
  ExpectReport("mb.set_randstate();",
               "method 'set_randstate' of class 'mailbox' takes at least 1 "
               "argument; 0 given",
               "18.13.5");
}

TEST(RandomNumberCallForms, SetRandstateWithTwoActualsOnAStdHandleIsRejected) {
  ExpectReport("mb.set_randstate(s, s);",
               "method 'set_randstate' of class 'mailbox' takes at most 1 "
               "argument; 2 given",
               "18.13.5");
}

TEST(RandomNumberCallForms, SetRandstateWithNoActualOnAUserHandleIsRejected) {
  ExpectReport("o.set_randstate();",
               "method 'set_randstate' of class 'C' takes at least 1 "
               "argument; 0 given",
               "18.13.5");
}

TEST(RandomNumberCallForms, SetRandstateWithTwoActualsOnAUserHandleIsRejected) {
  ExpectReport("o.set_randstate(s, s);",
               "method 'set_randstate' of class 'C' takes at most 1 "
               "argument; 2 given",
               "18.13.5");
}

TEST(RandomNumberCallForms, DISABLED_SetRandstateUsedAsAValueIsRejected) {
  ExpectReport("k = o.set_randstate(s);",
               "set_randstate() is a void function and yields no value",
               "18.13.5");
}

struct WantedReport {
  uint32_t line;
  const char* message;
  const char* subclause;
};

void ExpectReportsAlone(const std::string& src,
                        const std::vector<WantedReport>& wanted) {
  ElabFixture f;
  ElaborateSrc(src, f);
  for (const WantedReport& each : wanted) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), each.message, each.line,
                              each.subclause))
        << each.line << ": " << each.message;
  }
  EXPECT_EQ(f.diag.Diagnostics().size(), wanted.size());
}

TEST(RandomNumberMethodActuals, AWrongCountOnAUserObjectIsReported) {
  ExpectReportsAlone(
      "class Inner;\n"
      "  rand bit [3:0] y;\n"
      "endclass\n"
      "class C;\n"
      "  rand bit [3:0] x;\n"
      "  Inner in;\n"
      "  function void none();\n"
      "    this.srandom();\n"
      "  endfunction\n"
      "  function void two(string s);\n"
      "    this.set_randstate(s, s);\n"
      "  endfunction\n"
      "endclass\n"
      "class D extends C;\n"
      "endclass\n"
      "class G #(type T = int);\n"
      "  rand T v;\n"
      "endclass\n"
      "module m;\n"
      "  C o = new;\n"
      "  D d = new;\n"
      "  G #(byte) g = new;\n"
      "  C a[2];\n"
      "  string s;\n"
      "  function automatic C pick();\n"
      "    return o;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    o.in = new;\n"
      "    a[1] = o;\n"
      "    o.srandom();\n"
      "    o.srandom(1, 2);\n"
      "    o.srandom;\n"
      "    o.srandom(.sed(3));\n"
      "    s = o.get_randstate(1);\n"
      "    o.set_randstate();\n"
      "    o.set_randstate(s, s);\n"
      "    o.set_randstate;\n"
      "    o.set_randstate(.stat(s));\n"
      "    d.srandom();\n"
      "    g.srandom(1, 2);\n"
      "    a[1].srandom();\n"
      "    o.in.set_randstate();\n"
      "    pick().srandom(1, 2);\n"
      "    s = pick().get_randstate(1);\n"
      "  end\n"
      "endmodule\n",
      {{8, "method 'srandom' of class 'C' takes at least 1 argument; 0 given",
        "18.13.3"},
       {11,
        "method 'set_randstate' of class 'C' takes at most 1 argument; 2 given",
        "18.13.5"},
       {31, "method 'srandom' of class 'C' takes at least 1 argument; 0 given",
        "18.13.3"},
       {32, "method 'srandom' of class 'C' takes at most 1 argument; 2 given",
        "18.13.3"},
       {33, "method 'srandom' of class 'C' takes at least 1 argument; 0 given",
        "18.13.3"},
       {34, "no parameter 'sed' in 'srandom'", "18.13.3"},
       {35,
        "method 'get_randstate' of class 'C' takes at most 0 arguments; 1 "
        "given",
        "18.13.4"},
       {36,
        "method 'set_randstate' of class 'C' takes at least 1 argument; 0 "
        "given",
        "18.13.5"},
       {37,
        "method 'set_randstate' of class 'C' takes at most 1 argument; 2 given",
        "18.13.5"},
       {38,
        "method 'set_randstate' of class 'C' takes at least 1 argument; 0 "
        "given",
        "18.13.5"},
       {39, "no parameter 'stat' in 'set_randstate'", "18.13.5"},
       {40, "method 'srandom' of class 'D' takes at least 1 argument; 0 given",
        "18.13.3"},
       {41, "method 'srandom' of class 'G' takes at most 1 argument; 2 given",
        "18.13.3"},
       {42, "method 'srandom' of class 'C' takes at least 1 argument; 0 given",
        "18.13.3"},
       {43,
        "method 'set_randstate' of class 'Inner' takes at least 1 argument; 0 "
        "given",
        "18.13.5"},
       {44, "method 'srandom' of class 'C' takes at most 1 argument; 2 given",
        "18.13.3"},
       {45,
        "method 'get_randstate' of class 'C' takes at most 0 arguments; 1 "
        "given",
        "18.13.4"}});
}

TEST(RandomNumberMethodActuals, TheRightCountOnAUserObjectIsAccepted) {
  ExpectReportsAlone(
      "class Inner;\n"
      "  rand bit [3:0] y;\n"
      "endclass\n"
      "class C;\n"
      "  rand bit [3:0] x;\n"
      "  Inner in;\n"
      "  function void one(int n, string s);\n"
      "    this.srandom(n);\n"
      "    this.set_randstate(s);\n"
      "    s = this.get_randstate();\n"
      "  endfunction\n"
      "endclass\n"
      "class D extends C;\n"
      "endclass\n"
      "class G #(type T = int);\n"
      "  rand T v;\n"
      "endclass\n"
      "module m;\n"
      "  C o = new;\n"
      "  D d = new;\n"
      "  G #(byte) g = new;\n"
      "  C a[2];\n"
      "  string s;\n"
      "  function automatic C pick();\n"
      "    return o;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    o.in = new;\n"
      "    a[1] = o;\n"
      "    s = o.get_randstate();\n"
      "    s = o.get_randstate;\n"
      "    o.srandom(1);\n"
      "    o.srandom(.seed(3));\n"
      "    o.set_randstate(s);\n"
      "    o.set_randstate(.state(s));\n"
      "    d.srandom(4);\n"
      "    g.srandom(5);\n"
      "    a[1].srandom(6);\n"
      "    s = o.in.get_randstate();\n"
      "    o.in.set_randstate(s);\n"
      "    pick().srandom(7);\n"
      "    s = pick().get_randstate();\n"
      "  end\n"
      "endmodule\n",
      {});
}

TEST(RandomNumberMethodActuals, AWrongCountThroughATypeParameterIsReported) {
  ExpectReportsAlone(
      "class C;\n"
      "  rand bit [3:0] x;\n"
      "endclass\n"
      "class Holder #(type T = C);\n"
      "  T held;\n"
      "  function void none();\n"
      "    held.srandom();\n"
      "  endfunction\n"
      "endclass\n"
      "class Child #(type T = C) extends T;\n"
      "  string s;\n"
      "  function void two();\n"
      "    this.set_randstate(s, s);\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Holder #(C) h = new;\n"
      "  Child #(C) c = new;\n"
      "  initial begin\n"
      "    h.none();\n"
      "    c.two();\n"
      "  end\n"
      "endmodule\n",
      {{7, "method 'srandom' of class 'C' takes at least 1 argument; 0 given",
        "18.13.3"},
       {13,
        "method 'set_randstate' of class 'Child' takes at most 1 argument; 2 "
        "given",
        "18.13.5"}});
}

TEST(RandomNumberMethodActuals,
     TheRightCountThroughATypeParameterAndWithoutAPrefixIsAccepted) {
  ExpectReportsAlone(
      "class C;\n"
      "  rand bit [3:0] x;\n"
      "  string s;\n"
      "  function void plain(int n);\n"
      "    srandom(n);\n"
      "    s = get_randstate();\n"
      "    set_randstate(s);\n"
      "  endfunction\n"
      "endclass\n"
      "class Holder #(type T = C);\n"
      "  T held;\n"
      "  function void one(int n);\n"
      "    held = new;\n"
      "    held.srandom(n);\n"
      "  endfunction\n"
      "endclass\n"
      "class Child #(type T = C) extends T;\n"
      "  function void one();\n"
      "    this.set_randstate(this.get_randstate());\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  C o = new;\n"
      "  Holder #(C) h = new;\n"
      "  Child #(C) c = new;\n"
      "  initial begin\n"
      "    o.plain(1);\n"
      "    h.one(2);\n"
      "    c.one();\n"
      "  end\n"
      "endmodule\n",
      {});
}

TEST(RandomNumberMethodActuals, TheReportNamesTheClassATypeParameterIsGiven) {
  ExpectReportsAlone(
      "class C;\n"
      "  rand bit [3:0] x;\n"
      "endclass\n"
      "class D;\n"
      "  rand bit [3:0] y;\n"
      "endclass\n"
      "module sub;\n"
      "  parameter type T = C;\n"
      "  T o = new;\n"
      "  initial begin\n"
      "    o.srandom(1);\n"
      "    o.srandom();\n"
      "  end\n"
      "endmodule\n"
      "module m;\n"
      "  sub #(.T(D)) u ();\n"
      "endmodule\n",
      {{12, "method 'srandom' of class 'D' takes at least 1 argument; 0 given",
        "18.13.3"}});
}

}  // namespace
