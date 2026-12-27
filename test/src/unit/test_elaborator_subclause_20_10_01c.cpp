#include <gtest/gtest.h>

#include <string>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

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

}  // namespace
