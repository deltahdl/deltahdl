#include <gtest/gtest.h>

#include <fstream>
#include <ios>
#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string PulseThroughPath(const std::string& stem,
                             const std::string& pathpulse) {
  const std::string kPath = "/tmp/delta_c32_07b_" + stem + ".sdf";
  std::ofstream out(kPath, std::ios::trunc);
  out << "(DELAYFILE (CELL (CELLTYPE \"buf_cell\") (INSTANCE top/c) "
         "(DELAY (ABSOLUTE (PATHPULSE a y " +
             pathpulse + ")))))\n";
  out.close();
  SimFixture f;
  return RunCapture(
      "module buf_cell(input a, output y);\n"
      "  assign y = a;\n"
      "  specify\n"
      "    (a => y) = 7;\n"
      "  endspecify\n"
      "endmodule\n"
      "module top;\n"
      "  logic in;\n"
      "  wire out;\n"
      "  buf_cell c(.a(in), .y(out));\n"
      "  always @(out) if ($time > 0) $display(\"t=%0t y=%b\", $time, out);\n"
      "  initial begin\n"
      "    $sdf_annotate(\"" +
          kPath +
          "\");\n"
          "    in = 1;\n"
          "    #10 in = 0;\n"
          "    #4 in = 1;\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(SdfPulseLimitRun, LimitsAboveTheDelayRejectAsLimitsAtTheDelay) {
  const std::string kAtTheDelay = PulseThroughPath("at", "(7) (7)");
  EXPECT_EQ(kAtTheDelay, "t=7 y=1\n");
  EXPECT_EQ(PulseThroughPath("above", "(10) (20)"), kAtTheDelay);
}

TEST(SdfPulseLimitRun, AnErrorLimitAboveTheDelayFiltersAsOneAtTheDelay) {
  const std::string kAtTheDelay = PulseThroughPath("err_at", "(3) (7)");
  EXPECT_EQ(kAtTheDelay, "t=7 y=1\nt=17 y=x\nt=21 y=1\n");
  EXPECT_EQ(PulseThroughPath("err_above", "(3) (12)"), kAtTheDelay);
}

TEST(SdfPulseLimitRun, LimitsBelowThePulseLetItThrough) {
  EXPECT_EQ(PulseThroughPath("below", "(2) (3)"),
            "t=7 y=1\nt=17 y=0\nt=21 y=1\n");
}

}  // namespace
