#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(FileReadFunctions, ReadRejectedOnStandardOutputDescriptor) {
  SysTaskFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  integer c;\n"
      "  initial begin\n"
      "    c = $fgetc(32'h8000_0001);\n"
      "    $display(\"c=%0d\", c);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("c=-1"), std::string::npos) << out;
}

TEST(FileReadFunctions, ReadRejectedOnStandardErrorDescriptor) {
  SysTaskFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  integer c;\n"
      "  initial begin\n"
      "    c = $fgetc(32'h8000_0002);\n"
      "    $display(\"c=%0d\", c);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "c=-1\n");
}

}  // namespace
