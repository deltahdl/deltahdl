#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_param_value.h"

using namespace delta;

namespace {

TEST(ExpressionElaboration, PrefixIncrementElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin x = 8'd5; ++x; end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ExpressionElaboration, PostfixDecrementElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin x = 8'd5; x--; end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ExpressionElaboration, PostfixIncrementElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin x = 8'd5; x++; end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ExpressionElaboration, PrefixDecrementElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin x = 8'd5; --x; end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ExpressionElaboration, IncDecAsSubexpressionElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int x, y;\n"
      "  initial begin x = 5; y = ++x; end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ExpressionElaboration, EveryStepFoldsInAConstantFunction) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int integral(int n);\n"
      "    --n;\n"
      "    n--;\n"
      "    --n;\n"
      "    ++n;\n"
      "    n++;\n"
      "    n--;\n"
      "    return n;\n"
      "  endfunction\n"
      "  function automatic int stepped();\n"
      "    real x = 1.5;\n"
      "    ++x;\n"
      "    x++;\n"
      "    --x;\n"
      "    if (x == 2.5) return 1;\n"
      "    return 0;\n"
      "  endfunction\n"
      "  localparam int A = integral(9);\n"
      "  localparam int B = stepped();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "A"), 7);
  EXPECT_EQ(ParamValue(design, "B"), 1);
}

}  // namespace
