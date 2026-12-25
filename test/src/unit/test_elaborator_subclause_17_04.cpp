#include <gtest/gtest.h>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "parser/ast_expr.h"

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

TEST(CheckerContextInference, AnActualCallingAnotherSystemFunctionIsKept) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "checker k(logic v, event clk = $inferred_clock,\n"
      "          logic r = $inferred_disable);\n"
      "  a1: assert property (@clk disable iff (r) v);\n"
      "endchecker\n"
      "module m;\n"
      "  logic [3:0] b;\n"
      "  logic clk, rst;\n"
      "  default clocking @(posedge clk); endclocking\n"
      "  default disable iff rst;\n"
      "  k u1($onehot(b));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
  ASSERT_EQ(design->top_modules.size(), 1u);
  ASSERT_EQ(design->top_modules[0]->children.size(), 1u);
  const auto& bindings = design->top_modules[0]->children[0].port_bindings;
  ASSERT_EQ(bindings.size(), 3u);
  ASSERT_NE(bindings[0].connection, nullptr);
  EXPECT_EQ(bindings[0].connection->callee, "$onehot");
  ASSERT_NE(bindings[2].connection, nullptr);
  EXPECT_EQ(bindings[2].connection->text, "rst");
}

}  // namespace
