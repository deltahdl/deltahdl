#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(PrimarySim, ConstantPrimaryRealLiteral) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  parameter int P = 7;\n"
      "  logic [7:0] x;\n"
      "  initial x = P;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 7u);
}

TEST(PrimarySim, PrimaryStringLiteral) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  string s;\n"
      "  initial s = \"hello\";\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
}

TEST(PrimarySim, PrimaryIdentifier) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin a = 8'd99; b = a; end\n"
      "endmodule\n",
      f, "b");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(PrimarySim, PrimaryFunctionCall) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  function int add1(int a); return a + 1; endfunction\n"
      "  int x;\n"
      "  initial x = add1(5);\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 6u);
}

TEST(PrimarySim, PrimaryParenthesizedExpr) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = (3 + 4);\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 7u);
}

TEST(PrimarySim, BitSelectSimulates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] data;\n"
      "  logic x;\n"
      "  initial begin\n"
      "    data = 8'b10101010;\n"
      "    x = data[1];\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(PrimarySim, SizedIntegerLiteralSimulates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'hA5;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xA5u);
}

TEST(PrimarySim, NullSimulates) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    if (null == null) x = 8'd1;\n"
      "    else x = 8'd0;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
}

TEST(PrimarySim, PackageScopedEnumIdentifierSimulates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "package pkg;\n"
      "  typedef enum { COLOR_RED, COLOR_GREEN, COLOR_BLUE } color_t;\n"
      "endpackage\n"
      "module t;\n"
      "  import pkg::*;\n"
      "  int x;\n"
      "  initial x = COLOR_GREEN;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(PrimarySim, ConcatenationWithRangeSimulates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] x;\n"
      "  initial x = {4'hA, 4'h5}[3:0];\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x5u);
}

TEST(PrimarySim, ACastThroughUnitScopeTakesTheUnitsType) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "typedef logic [3:0] T;\n"
      "module t;\n"
      "  typedef logic [7:0] T;\n"
      "  logic [7:0] x, y;\n"
      "  initial begin\n"
      "    x = 8'hAB;\n"
      "    y = $unit::T'(x);\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xBu);
}

TEST(PrimarySim, AMemberPastASelectOfAUnitNameIsReadAndWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef struct {int p; int q;} s_t;\n"
                       "s_t sa [2];\n"
                       "module t;\n"
                       "  initial begin\n"
                       "    sa[0].p = 3; sa[1].p = 4; sa[1].q = 5;\n"
                       "    $unit::sa[1].p = 8;\n"
                       "    $display(\"%0d %0d %0d %0d\", $unit::sa[0].p,\n"
                       "        $unit::sa[1].p, $unit::sa[1].q, sa[1].p);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 8 5 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PrimarySim, ANamePastAnInstanceSelectUnderRootIsReadAndWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf; int x = 3; endmodule\n"
                       "module top;\n"
                       "  leaf u [1:0] ();\n"
                       "  initial begin\n"
                       "    #1 $root.top.u[1].x = 8;\n"
                       "    #1 $display(\"%0d %0d %0d\", $root.top.u[1].x,\n"
                       "        $root.top.u[0].x, u[1].x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "8 3 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
