#include <gtest/gtest.h>

#include <fstream>
#include <ios>
#include <string>

#include "fixture_simulator.h"
#include "helpers_preprocess_and_get.h"
#include "simulator/sim_context.h"
#include "simulator/specify.h"

using namespace delta;

namespace {

std::string RunWithTheOption(const std::string& src, SimFixture& f) {
  f.ctx.AcquireSpecifyManager().SetTimingCheckInvocationOptions({true, false});
  return PreprocessAndCapture(src, f);
}

std::string RunWithTheOption(const std::string& src) {
  SimFixture f;
  return RunWithTheOption(src, f);
}

std::string AnnotatedWindowDesign(const std::string& sdf_limits,
                                  const std::string& data_at) {
  const std::string kPath = "/tmp/delta_c31_09_01b_window.sdf";
  std::ofstream(kPath, std::ios::trunc)
      << "(DELAYFILE (TIMESCALE 1ns) (CELL (CELLTYPE \"top\") (INSTANCE top) "
         "(TIMINGCHECK (SETUPHOLD d (posedge r) " +
             sdf_limits + "))))";
  return "`timescale 1ns/1ns\n"
         "module top(output reg r = 0, output reg d = 0);\n"
         "  reg n = 0; integer cnt = 0;\n"
         "  specify\n"
         "    $setuphold(posedge r, d, -10, 20, n);\n"
         "  endspecify\n"
         "  always @(n) cnt = cnt + 1;\n"
         "  initial $sdf_annotate(\"" +
         kPath +
         "\", top);\n"
         "  initial begin\n"
         "    fork #100 r = 1; #" +
         data_at +
         " d = 1; join\n"
         "    #50 $display(\"%0d\", cnt);\n"
         "  end\n"
         "endmodule\n";
}

TEST(NegativeTimingCheckRun, AnnotatedWindowOfOneUnitNeverViolates) {
  std::string out;
  for (const char* data_at : {"104", "105"}) {
    out += RunWithTheOption(AnnotatedWindowDesign("(-4) (5)", data_at));
  }
  EXPECT_EQ(out, "0\n0\n");
}

TEST(NegativeTimingCheckRun, AnnotatedWindowOfTwoUnitsViolatesInside) {
  EXPECT_EQ(RunWithTheOption(AnnotatedWindowDesign("(-4) (6)", "105")), "1\n");
}

}  // namespace
