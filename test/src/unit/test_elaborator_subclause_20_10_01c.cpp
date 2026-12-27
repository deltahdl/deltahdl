#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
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

}  // namespace
