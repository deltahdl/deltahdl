#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::vector<std::string> ElabMessagesOf(const std::string& source) {
  ElabFixture ef;
  ElaborateSrc(source, ef, "t");
  std::vector<std::string> messages;
  for (const size_t kIndex :
       ef.diag.Diagnostics().Matching([](const Diagnostic& diag) {
         return diag.subclause == "20.10.1";
       })) {
    messages.push_back(ef.diag.Diagnostics()[kIndex].message);
  }
  std::ranges::sort(messages);
  return messages;
}

TEST(ElabSeverityTask, AMessageNamesTheScopeAndTheCellOfItsCall) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  $info(\"[%m][%l]\");\n"
      "  $warning(\"[%M][%L]\");\n"
      "  $error(\"[%m][%l]\");\n"
      "  $fatal(1, \"[%m][%l]\");\n"
      "  if (1) begin : g\n"
      "    $info(\"[%m][%l] %0d\", 7);\n"
      "  end\n"
      "  for (genvar i = 0; i < 2; i++) begin : L\n"
      "    $info(\"at %m\");\n"
      "  end\n"
      "endmodule\n",
      ef, "t");
  const DiagnosticView kDiags = ef.diag.Diagnostics();
  EXPECT_TRUE(ReportedWarning(kDiags, "': [t][work.t]", 2, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(kDiags, "': [t][work.t]", 3, "20.10.1"));
  EXPECT_TRUE(ReportedError(kDiags, "': [t][work.t]", 4, "20.10.1"));
  EXPECT_TRUE(ReportedError(kDiags, "': [t][work.t]", 5, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(kDiags, "': [t.g][work.t] 7", 7, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(kDiags, "': at t.L[0]", 10, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(kDiags, "': at t.L[1]", 10, "20.10.1"));
}

TEST(ElabSeverityTask, AConstantTimeIsShownInTheDefaultTimeFormat) {
  struct Case {
    std::string scale;
    std::string shown;
  };
  for (const Case& each :
       {Case{.scale = "timeunit 1ns; timeprecision 1ps;", .shown = "5000"},
        Case{.scale = "timeunit 10ns; timeprecision 100ps;", .shown = "500"},
        Case{.scale = "timeunit 1ns; timeprecision 1ns;", .shown = "5"}}) {
    ElabFixture ef;
    ElaborateSrc("module t;\n  " + each.scale +
                     "\n"
                     "  $info(\"[%t][%0t]\", 5, 5);\n"
                     "endmodule\n",
                 ef, "t");
    EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                                "': [" +
                                    std::string(20 - each.shown.size(), ' ') +
                                    each.shown + "][" + each.shown + "]",
                                3, "20.10.1"))
        << each.scale;
  }
}

TEST(ElabSeverityTask, AConstantIsShownAsAPatternByItsSingularValue) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  $info(\"[%p][%p]\", 8'd5, \"ab\");\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "': [5][\"ab\"]", 2, "20.10.1"));
}

TEST(ElabSeverityTask, EachSpecificationOfAMessageTakesItsOwnArgument) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  $info(\"%v=%0d %s %3h\", 1'b1, 7, \"ab\", 8'hc);\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(
      ReportedWarning(ef.diag.Diagnostics(), "=7 ab 00c", 2, "20.10.1"));
}

TEST(ElabSeverityTask, AnInstanceBelowTheTopShowsItsOwnPathAndCell) {
  EXPECT_EQ(ElabMessagesOf("module sub; $info(\"[%m][%l]\"); endmodule\n"
                           "module t; sub u[1:0](); endmodule\n"),
            (std::vector<std::string>{
                "elaboration INFO in scope 't.u[0]': [t.u[0]][work.sub]",
                "elaboration INFO in scope 't.u[1]': [t.u[1]][work.sub]"}));
}

TEST(ElabSeverityTask, AConstantFunctionShowsItsScopeCellAndTimeUnit) {
  EXPECT_EQ(
      ElabMessagesOf("timeunit 100ns; timeprecision 1ns;\n"
                     "function automatic int uf(int n);\n"
                     "  $info(\"[%m][%l][%0t]\", 5);\n"
                     "  return n;\n"
                     "endfunction\n"
                     "package pk;\n"
                     "  timeunit 10ns; timeprecision 1ns;\n"
                     "  function automatic int pf(int n);\n"
                     "    $info(\"[%m][%l][%0t]\", 5);\n"
                     "    return n;\n"
                     "  endfunction\n"
                     "endpackage\n"
                     "module sub;\n"
                     "  timeunit 1ns; timeprecision 1ns;\n"
                     "  function automatic int f(int n);\n"
                     "    begin : b $info(\"[%m][%l][%0t]\", 5); end\n"
                     "    return n;\n"
                     "  endfunction\n"
                     "  localparam int P = f(1) + uf(1) + pk::pf(1);\n"
                     "endmodule\n"
                     "module t;\n"
                     "  timeunit 1ns; timeprecision 1ns;\n"
                     "  sub u();\n"
                     "endmodule\n"),
      (std::vector<std::string>{
          "elaboration INFO in scope '$unit::uf': [$unit::uf][work.sub][500]",
          "elaboration INFO in scope 'pk::pf': [pk::pf][work.sub][50]",
          "elaboration INFO in scope 't.u.f.b': [t.u.f.b][work.sub][5]"}));
}

struct ShownPattern {
  std::string declared;
  std::string argument;
  std::string shown;
};

TEST(ElabSeverityTask, AnEnumeratedConstantIsShownAsAPatternByItsName) {
  const std::string kOutside =
      "typedef enum {U0, U1} u_t;\n"
      "class K; typedef enum {K0, K1} k_t; endclass\n"
      "package pk;\n"
      "  localparam int W = 4;\n"
      "  typedef enum {PA = W, PB} p_t;\n"
      "  localparam p_t PP = PB;\n"
      "endpackage\n";
  const std::string kEnum = "typedef enum {A, B = 2} e_t;";
  for (const ShownPattern& each : {
           ShownPattern{.declared = kEnum, .argument = "A", .shown = "A"},
           ShownPattern{.declared = kEnum, .argument = "B", .shown = "B"},
           ShownPattern{.declared = kEnum, .argument = "(B)", .shown = "B"},
           ShownPattern{.declared = kEnum + " localparam e_t L = B;",
                        .argument = "L",
                        .shown = "B"},
           ShownPattern{.declared = kEnum + " parameter e_t L = B;",
                        .argument = "L",
                        .shown = "B"},
           ShownPattern{.declared = kEnum + " typedef e_t a_t;"
                                            " localparam a_t L = B;",
                        .argument = "L",
                        .shown = "B"},
           ShownPattern{.declared = "localparam enum {X = 4, Y} L = Y;",
                        .argument = "L",
                        .shown = "Y"},
           ShownPattern{
               .declared = "enum {X = 4, Y} v;", .argument = "Y", .shown = "Y"},
           ShownPattern{
               .declared = "enum {S[2]} v;", .argument = "S1", .shown = "S1"},
           ShownPattern{.declared = "typedef enum byte {N = -1, Z} n_t;",
                        .argument = "N",
                        .shown = "N"},
           ShownPattern{.declared = kEnum, .argument = "e_t'(2)", .shown = "B"},
           ShownPattern{
               .declared = "typedef enum logic [1:0] {XX = 'x, S = 0} q_t;",
               .argument = "S",
               .shown = "S"},
           ShownPattern{.declared = "", .argument = "U1", .shown = "U1"},
           ShownPattern{.declared = "", .argument = "$unit::U1", .shown = "U1"},
           ShownPattern{.declared = "", .argument = "K::K1", .shown = "K1"},
           ShownPattern{.declared = "", .argument = "pk::PA", .shown = "PA"},
           ShownPattern{.declared = "", .argument = "pk::PP", .shown = "PB"},
           ShownPattern{
               .declared = "import pk::PB;", .argument = "PB", .shown = "PB"},
           ShownPattern{
               .declared = "import pk::*;", .argument = "PA", .shown = "PA"},
       }) {
    for (const char* specification : {"%p", "%0p", "%P"}) {
      EXPECT_EQ(ElabMessagesOf(kOutside + "module t;\n" + each.declared +
                               "\n$info(\"" + specification + "\", " +
                               each.argument + ");\nendmodule\n"),
                std::vector<std::string>{"elaboration INFO in scope 't': " +
                                         each.shown})
          << each.declared << " " << each.argument << " " << specification;
    }
  }
}

TEST(ElabSeverityTask, AConstantOfNoNameIsShownAsAPatternByItsNumber) {
  const std::string kEnum = "typedef enum byte {N = -1, B = 2} e_t;";
  for (const ShownPattern& each : {
           ShownPattern{.declared = kEnum, .argument = "e_t'(3)", .shown = "3"},
           ShownPattern{
               .declared = kEnum, .argument = "e_t'(-2)", .shown = "-2"},
           ShownPattern{.declared = kEnum, .argument = "B + 1", .shown = "3"},
           ShownPattern{.declared = kEnum, .argument = "B + 0", .shown = "2"},
           ShownPattern{.declared = kEnum, .argument = "int'(B)", .shown = "2"},
           ShownPattern{.declared = kEnum + " localparam L = B;",
                        .argument = "L",
                        .shown = "2"},
           ShownPattern{.declared = kEnum + " localparam int L = B;",
                        .argument = "L",
                        .shown = "2"},
           ShownPattern{.declared = "typedef enum logic [1:0] {A, B = 2} q_t;"
                                    " localparam q_t [1:0] L = {A, B};",
                        .argument = "L",
                        .shown = "2"},
           ShownPattern{.declared = "typedef enum logic {A, B} [1:0] q_t;"
                                    " localparam q_t L = {A, B};",
                        .argument = "L",
                        .shown = "1"},
           ShownPattern{
               .declared = kEnum + " typedef byte b_t; localparam b_t L = 2;",
               .argument = "L",
               .shown = "2"},
           ShownPattern{.declared = kEnum + " let twice(a) = a * 2;",
                        .argument = "twice(1)",
                        .shown = "2"},
       }) {
    EXPECT_EQ(
        ElabMessagesOf("module t;\n" + each.declared + "\n$info(\"%p\", " +
                       each.argument + ");\nendmodule\n"),
        std::vector<std::string>{"elaboration INFO in scope 't': " +
                                 each.shown})
        << each.declared << " " << each.argument;
  }
}

TEST(ElabSeverityTask, AnEnumerationIsReadInTheScopeOfTheMessage) {
  EXPECT_EQ(ElabMessagesOf("module sub #(parameter int W = 1);\n"
                           "  typedef enum {A = W, B = 9} e_t;\n"
                           "  $info(\"%p\", e_t'(5));\n"
                           "endmodule\n"
                           "module t;\n"
                           "  typedef enum {O = 3} e_t;\n"
                           "  sub u();\n"
                           "  sub #(5) v();\n"
                           "  if (1) begin : g\n"
                           "    typedef enum {G = 3} e_t;\n"
                           "    $info(\"%p %p\", e_t'(3), G);\n"
                           "  end\n"
                           "  $info(\"%p\", e_t'(3));\n"
                           "endmodule\n"),
            (std::vector<std::string>{"elaboration INFO in scope 't': O",
                                      "elaboration INFO in scope 't.g': G G",
                                      "elaboration INFO in scope 't.u': 5",
                                      "elaboration INFO in scope 't.v': A"}));
}

TEST(ElabSeverityTask, AConstantFunctionShowsItsEnumeratedLocalsByName) {
  const std::string kEnum = "typedef enum {A, B = 2} e_t;\n";
  struct Body {
    std::string text;
    std::string shown;
  };
  for (const Body& each : {
           Body{.text = "$info(\"%p\", x);", .shown = "B"},
           Body{.text = "e_t y; y = e_t'(0); $info(\"%p%p\", x, y);",
                .shown = "BA"},
           Body{.text = "e_t y = e_t'(2); $info(\"%p\", y);", .shown = "B"},
           Body{.text = "begin int x; x = 2; end $info(\"%p\", x);",
                .shown = "B"},
           Body{.text = "begin int x; x = 2; $info(\"%p\", x); end",
                .shown = "2"},
           Body{.text = "for (int x = 2; x < 3; x++) $info(\"%p\", x);",
                .shown = "2"},
           Body{.text = "typedef enum {C = 2} l_t; l_t y; y = C;"
                        " $info(\"%p\", y);",
                .shown = "C"},
           Body{.text = "f = e_t'(2); $info(\"%p\", f);", .shown = "B"},
           Body{.text = "int i; for (i = 0; i < 1; i++) $info(\"%p\", x);",
                .shown = "B"},
           Body{.text = "enum {C = 2} y; y = C; $info(\"%p%p\", y, C);",
                .shown = "CC"},
           Body{.text = "enum {C[2]} y; y = C1; $info(\"%p%p\", y, C0);",
                .shown = "C1C0"},
       }) {
    const std::string kFunction = std::format(
        "function automatic e_t f(e_t x);\n"
        "{}\n"
        "return x;\n"
        "endfunction\n",
        each.text);
    EXPECT_EQ(ElabMessagesOf(std::format("module t;\n"
                                         "{}{}"
                                         "localparam e_t P = f(B);\n"
                                         "endmodule\n",
                                         kEnum, kFunction)),
              std::vector<std::string>{"elaboration INFO in scope 't.f': " +
                                       each.shown})
        << each.text;
    EXPECT_EQ(
        ElabMessagesOf(std::format("package pk;\n"
                                   "{}{}"
                                   "endpackage\n"
                                   "module t;\n"
                                   "localparam pk::e_t P = pk::f(pk::B);\n"
                                   "endmodule\n",
                                   kEnum, kFunction)),
        std::vector<std::string>{"elaboration INFO in scope 'pk::f': " +
                                 each.shown})
        << each.text;
    EXPECT_EQ(ElabMessagesOf(std::format("{}{}"
                                         "module t;\n"
                                         "localparam e_t P = f(B);\n"
                                         "endmodule\n",
                                         kEnum, kFunction)),
              std::vector<std::string>{
                  "elaboration INFO in scope '$unit::f': " + each.shown})
        << each.text;
  }
}

constexpr const char* kConstants =
    "  parameter real R = 2.5;\n"
    "  localparam real LR = -0.125;\n"
    "  parameter shortreal SR = 0.75;\n"
    "  parameter int I = 7;\n"
    "  parameter string S = \"hi\";\n"
    "  localparam string LS = \"a longer string\";\n"
    "  parameter string E = \"\";\n"
    "  function automatic real half(int n);\n"
    "    return n / 2.0;\n"
    "  endfunction\n";

struct ShownArguments {
  std::string arguments;
  std::string shown;
};

void ExpectShown(const std::vector<ShownArguments>& cases) {
  for (const ShownArguments& each : cases) {
    EXPECT_EQ(
        ElabMessagesOf(std::format("module t;\n{}  $info({});\nendmodule\n",
                                   kConstants, each.arguments)),
        std::vector<std::string>{"elaboration INFO in scope 't': " +
                                 each.shown})
        << each.arguments;
  }
}

TEST(ElabSeverityTask, ARealConstantIsShownByItsValue) {
  ExpectShown({
      {.arguments = "\"%f|%e|%g|%0.1f|%8.2f|\", R, R, R, R, R",
       .shown = "2.500000|2.500000e+00|2.5|2.5|    2.50|"},
      {.arguments = "\"%f|%e|%g|%0.3f\", LR, LR, LR, LR",
       .shown = "-0.125000|-1.250000e-01|-0.125|-0.125"},
      {.arguments = "\"%f|%g\", SR, SR", .shown = "0.750000|0.75"},
  });
}

TEST(ElabSeverityTask, AStringConstantIsShownByItsCharacters) {
  ExpectShown({
      {.arguments = "\"[%s][%5s][%1s]\", S, S, S", .shown = "[hi][   hi][hi]"},
      {.arguments = "\"[%s]\", LS", .shown = "[a longer string]"},
      {.arguments = "\"[%s][%3s]\", E, E", .shown = "[][   ]"},
  });
}

TEST(ElabSeverityTask, AStringOfNoSpecificationIsShownByItsCharacters) {
  ExpectShown({
      {.arguments = "S", .shown = "hi"},
      {.arguments = "S, LS", .shown = "hia longer string"},
      {.arguments = "\"[\", E, \"]\"", .shown = "[]"},
      {.arguments = "{S, \"!\"}", .shown = "hi!"},
      {.arguments = "{\"a\", \"b\"}", .shown = "24930"},
  });
}

TEST(ElabSeverityTask, AStringConstantIsShownAsAPatternInQuotes) {
  ExpectShown({
      {.arguments = "\"%p|%p|%p\", S, LS, E",
       .shown = "\"hi\"|\"a longer string\"|\"\""},
      {.arguments = "\"%p\", {S, \"!\"}", .shown = "\"hi!\""},
  });
}

TEST(ElabSeverityTask, AnExpressionOfRealsOrStringsIsShownByItsValue) {
  ExpectShown({
      {.arguments = "\"%0.1f %s\", 2.5, \"hi\"", .shown = "2.5 hi"},
      {.arguments = "\"%0.2f|%0.2f|%0.1f\", R * 2.0, R + I, -R",
       .shown = "5.00|9.50|-2.5"},
      {.arguments = "\"%0.1f|%0.1f\", half(5), I > 3 ? R : LR",
       .shown = "2.5|2.5"},
      {.arguments = "\"[%s][%s][%s]\", {S, LS}, {2{S}}, {S, \"!\"}",
       .shown = "[hia longer string][hihi][hi!]"},
      {.arguments = "\"[%s][%s]\", {\"a\", \"b\"}, {2{\"ab\"}}",
       .shown = "[ab][abab]"},
  });
}

TEST(ElabSeverityTask, EachTaskShowsTheRealAndStringOfItsInstance) {
  const std::vector<std::string> kMessages = ElabMessagesOf(
      "module c #(parameter string S = \"hi\", parameter real R = 2.5);\n"
      "  $info(\"%s %0.2f\", S, R, , \"end\");\n"
      "  $warning(\"%s %0.2f\", S, R);\n"
      "  $error(\"%s %0.2f\", S, R);\n"
      "  $fatal(1, \"%s %0.2f\", S, R);\n"
      "endmodule\n"
      "module t;\n"
      "  c u();\n"
      "  c #(.S(\"other\"), .R(9.75)) v();\n"
      "  c w();\n"
      "  defparam w.S = \"later\";\n"
      "  defparam w.R = 1.25;\n"
      "endmodule\n");
  std::vector<std::string> expected;
  for (const std::string_view kSeverity :
       {"ERROR", "FATAL", "INFO", "WARNING"}) {
    for (const char* shown :
         {"t.u': hi 2.50", "t.v': other 9.75", "t.w': later 1.25"}) {
      expected.push_back(std::format("elaboration {} in scope '{}{}", kSeverity,
                                     shown, kSeverity == "INFO" ? " end" : ""));
    }
  }
  EXPECT_EQ(kMessages, expected);
}

TEST(ElabSeverityTask, ARealOrStringOfAnotherScopeIsShownByItsValue) {
  EXPECT_EQ(
      ElabMessagesOf("package p;\n"
                     "  parameter real PR = 6.5;\n"
                     "  parameter string PS = \"pkg\";\n"
                     "endpackage\n"
                     "localparam real UR = 0.75;\n"
                     "localparam string US = \"unit\";\n"
                     "class k;\n"
                     "  localparam real KR = 0.25;\n"
                     "  localparam string KS = \"cls\";\n"
                     "endclass\n"
                     "module t;\n"
                     "  import p::*;\n"
                     "  $info(\"%0.1f %s %0.1f %s\", PR, PS, p::PR, p::PS);\n"
                     "  $info(\"%0.2f %s\", k::KR, k::KS);\n"
                     "  $info(\"%0.2f %s\", UR, US);\n"
                     "  for (genvar i = 0; i < 2; i++) begin : g\n"
                     "    localparam real GR = i + 0.5;\n"
                     "    localparam string GS = {(i + 1){\"ab\"}};\n"
                     "    $info(\"%0.1f %s\", GR, GS);\n"
                     "  end\n"
                     "endmodule\n"),
      (std::vector<std::string>{
          "elaboration INFO in scope 't': 0.25 cls",
          "elaboration INFO in scope 't': 0.75 unit",
          "elaboration INFO in scope 't': 6.5 pkg 6.5 pkg",
          "elaboration INFO in scope 't.g[0]': 0.5 ab",
          "elaboration INFO in scope 't.g[1]': 1.5 abab",
      }));
}

TEST(ElabSeverityTask, AConstantFunctionShowsItsRealArgumentAndLocal) {
  EXPECT_EQ(ElabMessagesOf(
                "module t;\n"
                "  function automatic int f(real r);\n"
                "    real twice;\n"
                "    twice = r * 2.0;\n"
                "    $info(\"%0.2f %0.2f %0.1f\", r, twice, twice * 2.0);\n"
                "    return 1;\n"
                "  endfunction\n"
                "  localparam int P = f(1.5);\n"
                "endmodule\n"),
            std::vector<std::string>{
                "elaboration INFO in scope 't.f': 1.50 3.00 6.0"});
}

}  // namespace
