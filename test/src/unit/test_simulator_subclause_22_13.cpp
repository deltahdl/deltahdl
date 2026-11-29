#include <gtest/gtest.h>

#include "helpers_preprocess_and_get.h"

TEST(FileAndLineMacroSimulation, LineExpandsToCorrectValue) {
  auto result = PreprocessAndGet(
      "module t;\n"
      "  logic [31:0] result;\n"
      "  initial result = `__LINE__;\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(result, 3u);
}

TEST(FileAndLineMacroSimulation, LineValueDiffersPerLine) {
  auto result = PreprocessAndGet(
      "module t;\n"
      "  logic [31:0] result;\n"
      "  logic [31:0] dummy;\n"
      "  initial begin\n"
      "    dummy = `__LINE__;\n"
      "    result = `__LINE__;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(result, 6u);
}

TEST(FileAndLineMacroSimulation, FileExpandsToConsumableStringLiteral) {
  auto result = PreprocessAndGet(
      "module t;\n"
      "  logic result;\n"
      "  string s;\n"
      "  initial begin\n"
      "    s = `__FILE__;\n"
      "    result = (s == \"<test>\");\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(result, 1u);
}

TEST(FileAndLineMacroSimulation, LineDirectiveOverridesLineValueEndToEnd) {
  auto result = PreprocessAndGet(
      "module t;\n"
      "  logic [31:0] result;\n"
      "  `line 500 \"renamed.sv\" 0\n"
      "  initial result = `__LINE__;\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(result, 500u);
}
