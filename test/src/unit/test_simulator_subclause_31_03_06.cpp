#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_timing_check_one_time_step.h"

using namespace delta;

namespace {

constexpr const char* kDesignThroughTheCheck =
    "module top(\n"
    "    output logic clr,\n"
    "    output logic clk);\n"
    "  specify\n"
    "    $recrem(posedge clr, posedge clk, 24, 14);\n"
    "  endspecify\n"
    "  initial begin\n"
    "    clr = 1'b0;\n"
    "    clk = 1'b0;\n";

constexpr const char* kSimultaneousDesignThroughTheCheck =
    "module top(\n"
    "    output logic clr,\n"
    "    output logic clk);\n"
    "  specify\n"
    "    $recrem(posedge clr, posedge clk, 45, 27);\n"
    "  endspecify\n"
    "  initial begin\n"
    "    clr = 1'b0;\n"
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

TEST(DrivenTimingCheckEvaluation, RecremRecoverySideViolationInARunIsReported) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #404 clr = 1'b1;\n"
                              "    #19 clk = 1'b1;\n",
                              f));
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(), "$recrem violation: data signal",
      LineHolding(kDesignThroughTheCheck, "$recrem(posedge clr"), "31.3.6"));
}

TEST(DrivenTimingCheckEvaluation, RecremRemovalSideViolationInARunIsReported) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #436 clk = 1'b1;\n"
                              "    #2 clr = 1'b1;\n",
                              f));
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(), "$recrem violation: data signal",
      LineHolding(kDesignThroughTheCheck, "$recrem(posedge clr"), "31.3.6"));
}

TEST(DrivenTimingCheckEvaluation, RecremSatisfiedInARunReportsNothing) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #450 clr = 1'b1;\n"
                              "    #38 clk = 1'b1;\n",
                              f));
  EXPECT_EQ(FindDiag(f, "$recrem violation: data signal"), nullptr);
}

TEST(DrivenTimingCheckEvaluation,
     RecremDataTheRecoveryLimitAfterTheReferenceIsOutsideTheWindow) {
  SimFixture at_the_limit;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #404 clr = 1'b1;\n"
                              "    #24 clk = 1'b1;\n",
                              at_the_limit));
  EXPECT_EQ(FindDiag(at_the_limit, "$recrem violation: data signal"), nullptr);
  SimFixture inside;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #404 clr = 1'b1;\n"
                              "    #23 clk = 1'b1;\n",
                              inside));
  EXPECT_TRUE(ReportedWarning(
      inside.diag.Diagnostics(), "$recrem violation: data signal",
      LineHolding(kDesignThroughTheCheck, "$recrem(posedge clr"), "31.3.6"));
}

TEST(DrivenTimingCheckEvaluation,
     RecremDataTheRemovalLimitBeforeTheReferenceIsOutsideTheWindow) {
  SimFixture at_the_limit;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #436 clk = 1'b1;\n"
                              "    #14 clr = 1'b1;\n",
                              at_the_limit));
  EXPECT_EQ(FindDiag(at_the_limit, "$recrem violation: data signal"), nullptr);
  SimFixture inside;
  ASSERT_TRUE(RanWithStimulus(kDesignThroughTheCheck,
                              "    #436 clk = 1'b1;\n"
                              "    #13 clr = 1'b1;\n",
                              inside));
  EXPECT_TRUE(ReportedWarning(
      inside.diag.Diagnostics(), "$recrem violation: data signal",
      LineHolding(kDesignThroughTheCheck, "$recrem(posedge clr"), "31.3.6"));
}

TEST(DrivenTimingCheckEvaluation,
     RecremSimultaneousEventsWithReferenceAssignedFirstAreReported) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kSimultaneousDesignThroughTheCheck,
                              "    #466 clr = 1'b1;\n"
                              "    clk = 1'b1;\n",
                              f));
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(), "$recrem violation: data signal",
      LineHolding(kSimultaneousDesignThroughTheCheck, "$recrem(posedge clr"),
      "31.3.6"));
}

TEST(DrivenTimingCheckEvaluation,
     RecremSimultaneousEventsWithDataAssignedFirstAreReported) {
  SimFixture f;
  ASSERT_TRUE(RanWithStimulus(kSimultaneousDesignThroughTheCheck,
                              "    #466 clk = 1'b1;\n"
                              "    clr = 1'b1;\n",
                              f));
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(), "$recrem violation: data signal",
      LineHolding(kSimultaneousDesignThroughTheCheck, "$recrem(posedge clr"),
      "31.3.6"));
}

TEST(DrivenTimingCheckEvaluation,
     DISABLED_RecremZeroRecoveryInOneTimeStepReportsNothing) {
  EXPECT_TRUE(SilentInEitherOrder("$recrem(posedge r, posedge d, 0, 5);",
                                  "$recrem violation: data signal"));
}

TEST(DrivenTimingCheckEvaluation,
     DISABLED_RecremZeroRemovalInOneTimeStepViolates) {
  EXPECT_TRUE(ViolatesInEitherOrder("$recrem(posedge r, posedge d, 5, 0);",
                                    "$recrem violation: data signal",
                                    "31.3.6"));
}

TEST(DrivenTimingCheckEvaluation, RecremZeroLimitsInOneTimeStepReportNothing) {
  EXPECT_TRUE(SilentInEitherOrder("$recrem(posedge r, posedge d, 0, 0);",
                                  "$recrem violation: data signal"));
}

}  // namespace
