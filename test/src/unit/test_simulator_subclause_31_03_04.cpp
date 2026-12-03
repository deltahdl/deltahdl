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
    "    $removal(posedge rst, posedge clk, 18);\n"
    "  endspecify\n"
    "  initial begin\n"
    "    rst = 1'b0;\n"
    "    clk = 1'b0;\n";

constexpr const char* kZeroLimitDesignThroughTheCheck =
    "module top(\n"
    "    output logic rst,\n"
    "    output logic clk);\n"
    "  specify\n"
    "    $removal(posedge rst, clk, 0);\n"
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

TEST(DrivenTimingCheckEvaluation, RemovalViolationInARunIsReported) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #205 clk = 1'b1;\n"
                              "    #8 rst = 1'b1;\n",
                              f));
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(), "$removal violation: data signal",
      LineHolding(kDesignThroughTheCheck, "$removal(posedge rst"), "31.3.4"));
}

TEST(DrivenTimingCheckEvaluation, RemovalSatisfiedInARunReportsNothing) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #240 clk = 1'b1;\n"
                              "    #25 rst = 1'b1;\n",
                              f));
  EXPECT_EQ(FindDiag(f, "$removal violation: data signal"), nullptr);
}

TEST(DrivenTimingCheckEvaluation, RemovalInOneTimeStepReportsNothing) {
  EXPECT_TRUE(SilentInEitherOrder("$removal(posedge r, posedge d, 18);",
                                  "$removal violation: data signal"));
}

TEST(DrivenTimingCheckEvaluation, RemovalDataAfterReferenceReportsNothing) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #300 rst = 1'b1;\n"
                              "    #4 clk = 1'b1;\n",
                              f));
  EXPECT_EQ(FindDiag(f, "$removal violation: data signal"), nullptr);
}

TEST(DrivenTimingCheckEvaluation,
     RemovalDataTheLimitBeforeTheReferenceIsOutsideTheWindow) {
  SimFixture at_the_limit;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #240 clk = 1'b1;\n"
                              "    #18 rst = 1'b1;\n",
                              at_the_limit));
  EXPECT_EQ(FindDiag(at_the_limit, "$removal violation: data signal"), nullptr);
  SimFixture inside;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #240 clk = 1'b1;\n"
                              "    #17 rst = 1'b1;\n",
                              inside));
  EXPECT_TRUE(ReportedWarning(
      inside.diag.Diagnostics(), "$removal violation: data signal",
      LineHolding(kDesignThroughTheCheck, "$removal(posedge rst"), "31.3.4"));
}

TEST(DrivenTimingCheckEvaluation, ZeroLimitRemovalInOneTimeStepReportsNothing) {
  EXPECT_TRUE(SilentInEitherOrder("$removal(posedge r, posedge d, 0);",
                                  "$removal violation: data signal"));
}

TEST(DrivenTimingCheckEvaluation,
     ZeroLimitRemovalDataOneStepFromTheReferenceReportsNothing) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kZeroLimitDesignThroughTheCheck,
                              "    #240 clk = 1'b1;\n"
                              "    #1 rst = 1'b1;\n"
                              "    #1 clk = 1'b0;\n",
                              f));
  EXPECT_EQ(FindDiag(f, "$removal violation: data signal"), nullptr);
}

}  // namespace
