#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(SetupTimingCheckElaboration, ZeroLimitElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input d, clk);\n"
      "  specify\n"
      "    $setup(d, posedge clk, 0);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SetupTimingCheckElaboration, NegativeLiteralLimitRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input d, clk);\n"
      "  reg n = 0;\n"
      "  specify\n"
      "    $setup(d, posedge clk, -5, n);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "$setup timing check limit must be a non-negative "
                            "constant expression",
                            4, "31.3.1"));
}

TEST(SetupTimingCheckElaboration, NegativeSpecparamLimitRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input d, clk);\n"
      "  specify\n"
      "    specparam tSU = -3;\n"
      "    $setup(d, posedge clk, tSU);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "$setup timing check limit must be a non-negative "
                            "constant expression",
                            4, "31.3.1"));
}

TEST(SetupTimingCheckElaboration, NonNegativeSpecparamExpressionElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input d, clk);\n"
      "  specify\n"
      "    specparam tSU = 7;\n"
      "    $setup(d, posedge clk, tSU - 2);\n"
      "  endspecify\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SetupTimingCheckElaboration, NegativeFoldingLimitExpressionsRejected) {
  for (const char* limit : {"tSU - 10", "-(2 + 3)", "tSU * -1"}) {
    ElabFixture f;
    std::string src =
        "module m(input d, clk);\n"
        "  specify\n"
        "    specparam tSU = 3;\n"
        "    $setup(d, posedge clk, ";
    src += limit;
    src +=
        ");\n"
        "  endspecify\n"
        "endmodule\n";
    ElaborateSrc(src, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "$setup timing check limit must be a "
                              "non-negative constant expression",
                              4, "31.3.1"))
        << limit;
  }
}

std::string SetupWithLimit(const std::string& limit) {
  return "module m(input d, clk);\n"
         "  specparam tOut = -2, tLate = -1.5, tGap = 3;\n"
         "  specify\n"
         "    specparam tIn = tOut - 1;\n"
         "    $setup(d, posedge clk, " +
         limit +
         ");\n"
         "  endspecify\n"
         "endmodule\n";
}

TEST(SetupTimingCheckElaboration, NegativeLimitOfAnyFormRejected) {
  const char* const kLimits[] = {
      "tOut",      "tIn",        "tLate",        "-1.5",
      "tGap / -2", "(-2) ** 3",  "tGap - 3.5",   "tGap > 1 ? -1 : 1",
      "(1:-2:3)",  "(1:-2.5:3)", "tOut + tLate",
  };
  for (const char* const kLimit : kLimits) {
    ElabFixture f;
    ElaborateSrc(SetupWithLimit(kLimit), f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "$setup timing check limit must be a "
                              "non-negative constant expression",
                              5, "31.3.1"))
        << kLimit;
  }
}

TEST(SetupTimingCheckElaboration, LimitThatIsNotNegativeElaborates) {
  const char* const kLimits[] = {
      "64'hFFFF_FFFF_FFFF_FFFF",
      "-1 / 2",
      "-2 + 3",
      "1.5",
      "tGap",
      "tGap + tLate",
      "(-2) ** 2",
      "(-1:2:-3)",
      "(-1.5:2.5:-3.5)",
  };
  for (const char* const kLimit : kLimits) {
    ElabFixture f;
    auto* design = ElaborateSrc(SetupWithLimit(kLimit), f);
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.has_errors) << kLimit;
  }
}

}  // namespace
