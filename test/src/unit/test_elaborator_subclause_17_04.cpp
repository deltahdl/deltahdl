#include <gtest/gtest.h>

#include "fixture_elaborator.h"

using namespace delta;

namespace {

TEST(CheckerContextInference, AnInstanceWithAClockToInferIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "checker k(logic v, event clk = $inferred_clock);\n"
      "  a1: assert property (@clk v);\n"
      "endchecker\n"
      "module m;\n"
      "  bit a, clk;\n"
      "  default clocking @(posedge clk); endclocking\n"
      "  k u1(a);\n"
      "endmodule\n"
      "module n;\n"
      "  bit a, clk;\n"
      "  always @(posedge clk) begin\n"
      "    k u2(a);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

}  // namespace
