#include <gtest/gtest.h>

#include <fstream>
#include <ios>
#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string RunCellWithDevice(const std::string& stem,
                              const std::string& cell_body) {
  const std::string kPath = "/tmp/delta_c32_08_" + stem + ".sdf";
  std::ofstream out(kPath, std::ios::trunc);
  out << "(DELAYFILE (CELL (CELLTYPE \"dev_cell\") (INSTANCE top/c) "
         "(DELAY (ABSOLUTE (DEVICE (5) (3) (2) (40) (50) (60))))))\n";
  out.close();
  SimFixture f;
  return RunCapture(
      "primitive ubuf(output y, input a);\n"
      "  table\n"
      "    0 : 0;\n"
      "    1 : 1;\n"
      "  endtable\n"
      "endprimitive\n"
      "module dev_cell(input a, output y);\n" +
          cell_body +
          "endmodule\n"
          "module top;\n"
          "  logic in;\n"
          "  wire out;\n"
          "  dev_cell c(.a(in), .y(out));\n"
          "  always @(out) if ($time > 0) $display(\"t=%0t y=%b\", $time, "
          "out);\n"
          "  initial begin\n"
          "    $sdf_annotate(\"" +
          kPath +
          "\");\n"
          "    in = 0;\n"
          "    #10 in = 1;\n"
          "    #20 in = 0;\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(SdfThreeTransitionMapping, MoreThanThreeValuesOnAGateRunLoseTheExtras) {
  EXPECT_EQ(RunCellWithDevice("gate", "  buf g(y, a);\n"),
            "t=3 y=0\nt=15 y=1\nt=33 y=0\n");
}

TEST(SdfThreeTransitionMapping,
     DISABLED_MoreThanThreeValuesOnAUdpLoseTheExtras) {
  EXPECT_EQ(RunCellWithDevice("udp", "  ubuf u(y, a);\n"),
            "t=3 y=0\nt=15 y=1\nt=33 y=0\n");
}

}  // namespace
