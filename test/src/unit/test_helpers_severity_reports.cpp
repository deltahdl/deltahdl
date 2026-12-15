#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_severity_reports.h"

using namespace delta;

namespace {

TEST(SeverityReports, ARunThatPrintsAReportGivesItsMessage) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  initial $error(\"late\");\n"
                             "endmodule\n"),
            "ERROR: late\n");
}

void RunThatPrints(const char* text) {
  static_cast<void>(ReportedMessages(std::string("module t;\n"
                                                 "  initial $display(\"") +
                                     text +
                                     "\");\n"
                                     "endmodule\n"));
}

TEST(SeverityReports, ASeverityLineWithoutItsTimeFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(RunThatPrints("ERROR t: late"), "ERROR t: late");
}

TEST(SeverityReports, ASeverityLineWithAnotherPrefixFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(RunThatPrints("at 0: Warning in t"),
                          "at 0: Warning in t");
  EXPECT_NONFATAL_FAILURE(RunThatPrints("(0) info: late"), "(0) info: late");
  EXPECT_NONFATAL_FAILURE(RunThatPrints("[0] fatal t: late"),
                          "[0] fatal t: late");
}

TEST(SeverityReports, TextNamingNoSeverityRaisesNothing) {
  RunThatPrints("3 errors, called from $$error or information");
}

TEST(SeverityReports, TheEnginesOwnReportsAreNotTakenForTheRuns) {
  SimFixture f;
  ReportedRun run = RunReported(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd5\n"
      "endmodule\n",
      f);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expected ';', got 'endmodule'", 4, "12.3"));
  EXPECT_TRUE(run.reports.empty());
}

}  // namespace
