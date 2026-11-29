#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(WritememSim, ACallShortOfAMemoryNameIsReportedUnderEachTaskName) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    $writememh(\"/tmp/deltahdl_t2105_short_h.mem\");\n"
      "    $writememb(\"/tmp/deltahdl_t2105_short_b.mem\");\n"
      "    $display(\"alive\");\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "alive\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "$writememh takes a file name and a memory name, "
                            "and this call has fewer",
                            3, "21.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "$writememb takes a file name and a memory name, "
                            "and this call has fewer",
                            4, "21.5"));
}

TEST(WritememSim, ACallWithNoArgumentIsReportedUnderEachTaskName) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    $writememh();\n"
      "    $writememb();\n"
      "    $display(\"alive\");\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "alive\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "$writememh takes a file name and a memory name, "
                            "and this call has fewer",
                            3, "21.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "$writememb takes a file name and a memory name, "
                            "and this call has fewer",
                            4, "21.5"));
}

}  // namespace
