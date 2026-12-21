#include <gtest/gtest.h>

#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"
#include "parser/ast_expr.h"

using namespace delta;

namespace {

TEST(AggregateTypeParsing, ArrayDimensionsQuery) {
  auto r = Parse(
      "module t;\n"
      "  int arr[4][8];\n"
      "  initial x = $dimensions(arr);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  ASSERT_NE(stmt->rhs, nullptr);
  EXPECT_EQ(stmt->rhs->kind, ExprKind::kSystemCall);
  EXPECT_EQ(stmt->rhs->callee, "$dimensions");
}

TEST(AggregateTypeParsing, ArraySizeQuery) {
  auto r = Parse(
      "module t;\n"
      "  int arr[4];\n"
      "  initial x = $size(arr);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* stmt = FirstInitialStmt(r);
  ASSERT_NE(stmt, nullptr);
  ASSERT_NE(stmt->rhs, nullptr);
  EXPECT_EQ(stmt->rhs->kind, ExprKind::kSystemCall);
  EXPECT_EQ(stmt->rhs->callee, "$size");
}

TEST(UtilitySystemTaskParsing, ArrayLeftFunction) {
  auto r = Parse(
      "module m;\n"
      "  logic [7:0] arr;\n"
      "  initial begin\n"
      "    int x;\n"
      "    x = $left(arr);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(UtilitySystemTaskParsing, ArrayRightFunction) {
  auto r = Parse(
      "module m;\n"
      "  logic [7:0] arr;\n"
      "  initial begin\n"
      "    int x;\n"
      "    x = $right(arr);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(UtilitySystemTaskParsing, ArrayHighLowFunctions) {
  auto r = Parse(
      "module m;\n"
      "  logic [15:0] mem [0:255];\n"
      "  initial begin\n"
      "    $display(\"high=%0d low=%0d\", $high(mem), $low(mem));\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(UtilitySystemTaskParsing, ArrayIncrementFunction) {
  auto r = Parse(
      "module m;\n"
      "  logic [7:0] arr;\n"
      "  initial begin\n"
      "    int x;\n"
      "    x = $increment(arr);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(UtilitySystemTaskParsing, ArraySizeWithDimArg) {
  auto r = Parse(
      "module m;\n"
      "  logic [7:0] mem [0:15];\n"
      "  initial begin\n"
      "    int x;\n"
      "    x = $size(mem, 2);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(UtilitySystemTaskParsing, ArrayUnpackedDimensionsFunction) {
  auto r = Parse(
      "module m;\n"
      "  logic arr [4][8];\n"
      "  initial begin\n"
      "    int d;\n"
      "    d = $unpacked_dimensions(arr);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(UtilitySystemTaskParsing, ArrayDimensionsOfDataType) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    int d;\n"
      "    d = $dimensions(logic [3:0]);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(UtilitySystemTaskParsing, ArrayLeftOfDataType) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    int x;\n"
      "    x = $left(byte);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(UtilitySystemTaskParsing, ArraySizeOfDataTypeWithDimArg) {
  auto r = Parse(
      "module m;\n"
      "  initial begin\n"
      "    int x;\n"
      "    x = $size(logic [3:0], 1);\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(ArrayQueryArguments, ASecondArgumentToAOneOperandFunctionIsReported) {
  auto r = Parse(
      "module t;\n"
      "  int a[2][3];\n"
      "  int x, y, z;\n"
      "  initial begin\n"
      "    x = $dimensions(a, 2);\n"
      "    y = $unpacked_dimensions(a, 2);\n"
      "    z = $dimensions(a);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$dimensions' takes exactly one argument",
      5, "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags,
      "array query function '$unpacked_dimensions' takes exactly one argument",
      6, "20.7"));
  EXPECT_EQ(r.diags.ErrorCount(), 2u);
}

TEST(ArrayQueryArguments, AOneOperandFunctionWithNoArgumentIsReported) {
  auto r = Parse(
      "module t;\n"
      "  int x, y, z;\n"
      "  initial begin\n"
      "    x = $dimensions();\n"
      "    y = $unpacked_dimensions();\n"
      "    z = $unpacked_dimensions(x);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$dimensions' takes exactly one argument",
      4, "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags,
      "array query function '$unpacked_dimensions' takes exactly one argument",
      5, "20.7"));
  EXPECT_EQ(r.diags.ErrorCount(), 2u);
}

TEST(ArrayQueryArguments,
     APerDimensionFunctionWithNoneOrThreeArgumentsIsReported) {
  auto r = Parse(
      "module t;\n"
      "  int a[2][3];\n"
      "  int r[8];\n"
      "  initial begin\n"
      "    r[0] = $size();\n"
      "    r[1] = $size(a, 1, 2);\n"
      "    r[2] = $left(a, 1, 2);\n"
      "    r[3] = $right(a, 1, 2);\n"
      "    r[4] = $low(a, 1, 2);\n"
      "    r[5] = $high(a, 1, 2);\n"
      "    r[6] = $increment(a, 1, 2);\n"
      "    r[7] = $size(a, 2);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$size' takes one or two arguments", 5,
      "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$size' takes one or two arguments", 6,
      "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$left' takes one or two arguments", 7,
      "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$right' takes one or two arguments", 8,
      "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$low' takes one or two arguments", 9,
      "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$high' takes one or two arguments", 10,
      "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$increment' takes one or two arguments",
      11, "20.7"));
  EXPECT_EQ(r.diags.ErrorCount(), 7u);
}

TEST(ArrayQueryArguments, AQueryWithoutAnArgumentListIsReported) {
  auto r = Parse(
      "module t;\n"
      "  int a[2];\n"
      "  int x, y, z;\n"
      "  initial begin\n"
      "    x = $size;\n"
      "    y = $dimensions;\n"
      "    z = $size(a);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$size' takes one or two arguments", 5,
      "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$dimensions' takes exactly one argument",
      6, "20.7"));
  EXPECT_EQ(r.diags.ErrorCount(), 2u);
}

TEST(ArrayQueryArguments, AnEmptyArgumentIsReported) {
  auto r = Parse(
      "module t;\n"
      "  int a[2];\n"
      "  int x, y, z;\n"
      "  initial begin\n"
      "    x = $size(, 1);\n"
      "    y = $left(a, );\n"
      "    z = $left(a, 1);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$size' leaves argument 1 empty", 5,
      "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$left' leaves argument 2 empty", 6,
      "20.7"));
  EXPECT_EQ(r.diags.ErrorCount(), 2u);
}

TEST(ArrayQueryArguments, AClockingEventArgumentIsReported) {
  auto r = Parse(
      "module t;\n"
      "  logic clk;\n"
      "  int a[2];\n"
      "  int x, y, z;\n"
      "  initial begin\n"
      "    x = $size(a, @(posedge clk));\n"
      "    y = $dimensions(a, @(posedge clk));\n"
      "    z = $high(a, 1);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$size' takes no clocking event", 6,
      "20.7"));
  EXPECT_TRUE(ReportedError(
      r.diags, "array query function '$dimensions' takes no clocking event", 7,
      "20.7"));
  EXPECT_EQ(r.diags.ErrorCount(), 2u);
}

}  // namespace
