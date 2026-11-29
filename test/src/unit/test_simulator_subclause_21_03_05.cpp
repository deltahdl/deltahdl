#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(FilePositioning, RewindReturnsMinusOneOnInvalidDescriptor) {
  SysTaskFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  integer r;\n"
      "  initial begin\n"
      "    r = $rewind(32'h0001_2345);\n"
      "    $display(\"r=%0d\", r);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("r=-1"), std::string::npos) << out;
}

TEST(FilePositioning, PositioningErrorCauseReportedThroughFerror) {
  SysTaskFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  integer p, e;\n"
      "  reg [639:0] msg;\n"
      "  initial begin\n"
      "    p = $ftell(32'h0001_2345);\n"
      "    e = $ferror(32'h0001_2345, msg);\n"
      "    $display(\"p=%0d nz=%0d has_msg=%0d\", p, e != 0, msg != 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("p=-1 nz=1 has_msg=1"), std::string::npos) << out;
}

}  // namespace
