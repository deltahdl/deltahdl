#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

TEST(LoopStatementElaboration, WhileLoop) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    while (x > 0) x = x - 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LoopStatementElaboration, ConstantFunctionWhileReadsBitsAbove63) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f();\n"
      "    int k = 0;\n"
      "    while (128'h1_0000_0000_0000_0000) begin\n"
      "      k++;\n"
      "      if (k == 4) return k;\n"
      "    end\n"
      "    return 0;\n"
      "  endfunction\n"
      "  localparam int Q = f();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* q = FindParam(design, "m", "Q");
  ASSERT_NE(q, nullptr);
  ASSERT_TRUE(q->is_resolved);
  EXPECT_EQ(q->resolved_value, 4);
}

TEST(LoopStatementElaboration, AConstantWhileRunsWhileItsConditionHolds) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int halvings(int n);\n"
      "    int k = 0;\n"
      "    while (n > 1) begin\n"
      "      n = n / 2;\n"
      "      k++;\n"
      "    end\n"
      "    return k;\n"
      "  endfunction\n"
      "  function automatic int leaves();\n"
      "    int k = 0;\n"
      "    while (1) begin\n"
      "      k++;\n"
      "      if (k == 7) break;\n"
      "    end\n"
      "    return k;\n"
      "  endfunction\n"
      "  localparam int A = halvings(1);\n"
      "  localparam int B = halvings(40);\n"
      "  localparam int C = leaves();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "A"), 0);
  EXPECT_EQ(ParamValue(design, "B"), 5);
  EXPECT_EQ(ParamValue(design, "C"), 7);
}

}  // namespace
