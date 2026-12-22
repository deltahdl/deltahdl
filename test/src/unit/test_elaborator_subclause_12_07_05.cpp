#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_param_value.h"

using namespace delta;

namespace {

TEST(LoopStatementElaboration, DoWhileLoop) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    do x = x + 8'd1; while (x < 8'd10);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LoopStatementElaboration, AConstantFunctionTestsADoWhileAfterItsBody) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int once(int n);\n"
      "    do n = n + 1; while (n < 0);\n"
      "    return n;\n"
      "  endfunction\n"
      "  function automatic int count(int step);\n"
      "    int k = 0;\n"
      "    int n = 0;\n"
      "    do begin\n"
      "      k++;\n"
      "      n = n + step;\n"
      "    end while (n < 10);\n"
      "    return k;\n"
      "  endfunction\n"
      "  localparam int A = once(5);\n"
      "  localparam int B = once(-3);\n"
      "  localparam int C = count(3);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "A"), 6);
  EXPECT_EQ(ParamValue(design, "B"), 0);
  EXPECT_EQ(ParamValue(design, "C"), 4);
}

TEST(LoopStatementElaboration, AJumpInAConstantDoWhile) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int leaves();\n"
      "    int k = 0;\n"
      "    do begin\n"
      "      k++;\n"
      "      if (k == 3) break;\n"
      "    end while (k < 10);\n"
      "    return k;\n"
      "  endfunction\n"
      "  function automatic int returns();\n"
      "    int k = 0;\n"
      "    do begin\n"
      "      k++;\n"
      "      if (k == 5) return k * 10;\n"
      "    end while (k < 10);\n"
      "    return k;\n"
      "  endfunction\n"
      "  function automatic int skips();\n"
      "    int k = 0;\n"
      "    int s = 0;\n"
      "    do begin\n"
      "      k++;\n"
      "      if (k % 2 == 0) continue;\n"
      "      s = s + k;\n"
      "    end while (k < 4);\n"
      "    return s;\n"
      "  endfunction\n"
      "  localparam int A = leaves();\n"
      "  localparam int B = returns();\n"
      "  localparam int C = skips();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "A"), 3);
  EXPECT_EQ(ParamValue(design, "B"), 50);
  EXPECT_EQ(ParamValue(design, "C"), 4);
}

}  // namespace
