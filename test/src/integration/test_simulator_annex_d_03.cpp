#include <gtest/gtest.h>

#include <string>

#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string SteppedPatterns(const std::string& fill) {
  std::string src =
      "module top;\n"
      "  logic [1:3] m [1:2];\n"
      "  integer i;\n"
      "  wire a, b, c;\n"
      "  assign {a, b, c} = $getpattern(m[i]);\n"
      "  initial begin\n";
  src += fill;
  src +=
      "    i = 1;\n"
      "    #1 $display(\"%b%b%b\", a, b, c);\n"
      "    i = 2;\n"
      "    #1 $display(\"%b%b%b\", a, b, c);\n"
      "  end\n"
      "endmodule\n";
  return src;
}

TEST(GetpatternSim, PatternsLoadedByReadmembAreDriven) {
  ScratchDir tmp;
  auto path = tmp.Write("patt.mem", "011\n100\n");
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          SteppedPatterns("    $readmemb(\"" + path.string() + "\", m);\n"), f),
      "011\n100\n");
}

TEST(GetpatternSim, PatternsLoadedByReadmemhAreDriven) {
  ScratchDir tmp;
  auto path = tmp.Write("patt.mem", "3\n4\n");
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          SteppedPatterns("    $readmemh(\"" + path.string() + "\", m);\n"), f),
      "011\n100\n");
}

}  // namespace
