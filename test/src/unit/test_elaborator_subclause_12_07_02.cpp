#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_param_value.h"

using namespace delta;

namespace {

TEST(LoopStatementElaboration, RepeatLoop) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    repeat (10) x = x + 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LoopStatementElaboration, AConstantRepeatReadsItsCountOnce) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int count(int n);\n"
      "    int k = 0;\n"
      "    repeat (n) begin\n"
      "      n = n + 1;\n"
      "      k++;\n"
      "    end\n"
      "    return k;\n"
      "  endfunction\n"
      "  localparam int A = count(3);\n"
      "  localparam int B = count(0);\n"
      "  localparam int C = count(-2);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "A"), 3);
  EXPECT_EQ(ParamValue(design, "B"), 0);
  EXPECT_EQ(ParamValue(design, "C"), 0);
}

TEST(LoopStatementElaboration, AJumpInAConstantRepeat) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int leaves();\n"
      "    int k = 0;\n"
      "    repeat (10) begin\n"
      "      k++;\n"
      "      if (k == 4) break;\n"
      "    end\n"
      "    return k;\n"
      "  endfunction\n"
      "  function automatic int returns();\n"
      "    int k = 0;\n"
      "    repeat (10) begin\n"
      "      k++;\n"
      "      if (k == 6) return k * 2;\n"
      "    end\n"
      "    return 0;\n"
      "  endfunction\n"
      "  function automatic int skips();\n"
      "    int k = 0;\n"
      "    int s = 0;\n"
      "    repeat (5) begin\n"
      "      k++;\n"
      "      if (k == 2) continue;\n"
      "      s = s + k;\n"
      "    end\n"
      "    return s;\n"
      "  endfunction\n"
      "  localparam int A = leaves();\n"
      "  localparam int B = returns();\n"
      "  localparam int C = skips();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "A"), 4);
  EXPECT_EQ(ParamValue(design, "B"), 12);
  EXPECT_EQ(ParamValue(design, "C"), 13);
}

}  // namespace
