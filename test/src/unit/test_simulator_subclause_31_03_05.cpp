#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_timing_check_one_time_step.h"

using namespace delta;

namespace {

constexpr const char* kDesignThroughTheCheck =
    "module top(\n"
    "    output logic rst,\n"
    "    output logic clk);\n"
    "  specify\n"
    "    $recovery(posedge rst, posedge clk, 22);\n"
    "  endspecify\n"
    "  initial begin\n"
    "    rst = 1'b0;\n"
    "    clk = 1'b0;\n";

constexpr const char* kZeroLimitDesignThroughTheCheck =
    "module top(\n"
    "    output logic rst,\n"
    "    output logic clk);\n"
    "  specify\n"
    "    $recovery(posedge rst, clk, 0);\n"
    "  endspecify\n"
    "  initial begin\n"
    "    rst = 1'b0;\n"
    "    clk = 1'b0;\n";

bool RanWithStimulus(const char* design, const std::string& stimulus,
                     SimFixture& f) {
  auto* rtl = ElaborateSrc(std::string(design) + stimulus +
                               "  end\n"
                               "endmodule\n",
                           f);
  if (rtl == nullptr || f.has_errors) return false;
  LowerAndRun(rtl, f);
  return true;
}

TEST(DrivenTimingCheckEvaluation, RecoveryViolationInARunIsReported) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #302 rst = 1'b1;\n"
                              "    #10 clk = 1'b1;\n",
                              f));
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(), "$recovery violation: data signal",
      LineHolding(kDesignThroughTheCheck, "$recovery(posedge rst"), "31.3.5"));
}

TEST(DrivenTimingCheckEvaluation, RecoverySatisfiedInARunReportsNothing) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #345 rst = 1'b1;\n"
                              "    #37 clk = 1'b1;\n",
                              f));
  EXPECT_EQ(FindDiag(f, "$recovery violation: data signal"), nullptr);
}

TEST(DrivenTimingCheckEvaluation, RecoveryInOneTimeStepViolatesInEitherOrder) {
  EXPECT_TRUE(ViolatesInEitherOrder("$recovery(posedge r, posedge d, 22);",
                                    "$recovery violation: data signal",
                                    "31.3.5"));
}

TEST(DrivenTimingCheckEvaluation,
     ZeroLimitRecoveryInOneTimeStepReportsNothing) {
  EXPECT_TRUE(SilentInEitherOrder("$recovery(posedge r, posedge d, 0);",
                                  "$recovery violation: data signal"));
}

TEST(DrivenTimingCheckEvaluation,
     RecoveryDataTheLimitAfterTheReferenceIsOutsideTheWindow) {
  SimFixture at_the_limit;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #345 rst = 1'b1;\n"
                              "    #22 clk = 1'b1;\n",
                              at_the_limit));
  EXPECT_EQ(FindDiag(at_the_limit, "$recovery violation: data signal"),
            nullptr);
  SimFixture inside;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #345 rst = 1'b1;\n"
                              "    #21 clk = 1'b1;\n",
                              inside));
  EXPECT_TRUE(ReportedWarning(
      inside.diag.Diagnostics(), "$recovery violation: data signal",
      LineHolding(kDesignThroughTheCheck, "$recovery(posedge rst"), "31.3.5"));
}

TEST(DrivenTimingCheckEvaluation,
     RecoveryDataJustBeforeTheReferenceReportsNothing) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #344 clk = 1'b1;\n"
                              "    #1 rst = 1'b1;\n",
                              f));
  EXPECT_EQ(FindDiag(f, "$recovery violation: data signal"), nullptr);
}

TEST(DrivenTimingCheckEvaluation,
     ZeroLimitRecoveryDataOneStepFromTheReferenceReportsNothing) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kZeroLimitDesignThroughTheCheck,
                              "    #344 clk = 1'b1;\n"
                              "    #1 rst = 1'b1;\n"
                              "    #1 clk = 1'b0;\n",
                              f));
  EXPECT_EQ(FindDiag(f, "$recovery violation: data signal"), nullptr);
}

}  // namespace
