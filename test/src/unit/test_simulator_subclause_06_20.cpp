#include <gtest/gtest.h>

#include <cstdint>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_operand_sweep.h"

using namespace delta;

namespace {

TEST(ParameterConstantSim, ByteLocalparamFromACharacterLiteralIsItsCode) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  localparam byte colon1 = \":\";\n"
                 "  initial $display(\"%0d %0d\", colon1, $bits(colon1));\n"
                 "endmodule\n",
                 f),
      "58 8\n");
}

TEST(ParameterConstantSim, LogicParameterFromALiteralIsOneBit) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  parameter logic flag = 1;\n"
                       "  initial $display(\"%0d %b\", $bits(flag), flag);\n"
                       "endmodule\n",
                       f),
            "1 1\n");
}

TEST(ParameterConstantSim, AnAssignmentReadsAConstantByItsWholeValue) {
  constexpr std::string_view kTwo = "localparam L = 2; logic [3:0] a, b";
  ExpectAssignSweep(kTwo, "L ? a : 4'd0", 1,
                    [](uint64_t a, uint64_t) { return a; });
  ExpectAssignSweep(kTwo, "L && a", 1,
                    [](uint64_t a, uint64_t) -> uint64_t { return a != 0; });
}

}  // namespace
