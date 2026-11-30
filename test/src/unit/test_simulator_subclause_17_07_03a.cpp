#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(CheckerSchedulingSemantics,
     ANonblockingUpdateOfACheckerVariableLandsInReNba) {
  SimFixture f;
  std::string out = RunCapture(
      "checker chk(logic clk, logic p);\n"
      "  bit v = 0;\n"
      "  always_ff @(posedge clk) v <= 1'b1;\n"
      "  initial @(posedge p) a1: assert (v == 1'b1) $display(\"after\");\n"
      "    else $display(\"before\");\n"
      "endchecker\n"
      "module top;\n"
      "  logic clk = 0, p1 = 0, p = 0;\n"
      "  chk c(clk, p);\n"
      "  program pr;\n"
      "    initial begin\n"
      "      @(posedge clk) p1 <= 1'b1;\n"
      "      @(p1) p <= 1'b1;\n"
      "      #5;\n"
      "    end\n"
      "  endprogram\n"
      "  initial #10 clk = 1;\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("after\n"), std::string::npos) << out;
  EXPECT_EQ(out.find("before\n"), std::string::npos) << out;
}

TEST(CheckerSchedulingSemantics, AlwaysFfReadsTheCheckersSequenceEndPoint) {
  SimFixture f;
  auto* hits = RunAndFindVar(
      "checker chk(logic a, logic clk);\n"
      "  sequence s; @(posedge clk) a ##1 a; endsequence\n"
      "  bit t;\n"
      "  int hits = 0;\n"
      "  always_ff @(posedge clk) t <= s.triggered;\n"
      "  always_ff @(posedge clk) if (s.triggered) hits <= hits + 1;\n"
      "endchecker\n"
      "module top;\n"
      "  logic clk = 0, a = 0;\n"
      "  always #5 clk = ~clk;\n"
      "  chk c(a, clk);\n"
      "  initial begin #2 a = 1; #30 a = 0; #20 $finish; end\n"
      "endmodule\n",
      f, "c.hits");
  ASSERT_NE(hits, nullptr);
  EXPECT_EQ(hits->value.ToUint64(), 2u);
}

}  // namespace
