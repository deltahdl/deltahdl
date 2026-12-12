#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(AdditionBitLength, SameWidthLhsDropsCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [15:0] a, b;\n"
      "  logic [15:0] sumA;\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "    sumA = a + b;\n"
      "  end\n"
      "endmodule\n",
      f, "sumA");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x0000u);
}

TEST(AdditionBitLength, WiderLhsPreservesCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [15:0] a, b;\n"
      "  logic [16:0] sumB;\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "    sumB = a + b;\n"
      "  end\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x10000u);
}

TEST(AdditionBitLength, ContinuousAssignWiderLhsPreservesCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [15:0] a, b;\n"
      "  wire  [16:0] sumB;\n"
      "  assign sumB = a + b;\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "  end\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x10000u);
}

TEST(AdditionBitLength, NonblockingAssignWiderLhsPreservesCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [15:0] a, b;\n"
      "  logic [16:0] sumB;\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "    sumB <= a + b;\n"
      "  end\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x10000u);
}

TEST(AdditionBitLength, SingleBitOperandsCarryIntoTwoBitLhs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic a, b;\n"
      "  logic [1:0] sumB;\n"
      "  initial begin\n"
      "    a = 1'b1;\n"
      "    b = 1'b1;\n"
      "    sumB = a + b;\n"
      "  end\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x2u);
}

TEST(AdditionBitLength, LiteralOperandsWiderLhsPreservesCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [16:0] sumB;\n"
      "  initial sumB = 16'hFFFF + 16'h0001;\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x10000u);
}

TEST(AdditionBitLength, DeclarationInitializerWiderLhsPreservesCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [16:0] sumB = 16'hFFFF + 16'h0001;\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x10000u);
}

TEST(AdditionBitLength, FunctionBodyWiderLhsPreservesCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [15:0] a, b;\n"
      "  logic [16:0] sumB;\n"
      "  function void add();\n"
      "    sumB = a + b;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "    add();\n"
      "  end\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x10000u);
}

TEST(AdditionBitLength, TaskBodyWiderLhsPreservesCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [15:0] a, b;\n"
      "  logic [16:0] sumB;\n"
      "  task add();\n"
      "    sumB = a + b;\n"
      "  endtask\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "    add();\n"
      "  end\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x10000u);
}

TEST(AdditionBitLength, FunctionBodySameWidthLhsStillDropsCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [15:0] a, b;\n"
      "  logic [15:0] sumA;\n"
      "  function void add();\n"
      "    sumA = a + b;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "    add();\n"
      "  end\n"
      "endmodule\n",
      f, "sumA");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x0000u);
}

TEST(AdditionBitLength, ClassMethodTaskWiderLhsPreservesCarry) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "class C;\n"
      "  task add(input logic [15:0] a, input logic [15:0] b,\n"
      "           output logic [16:0] s);\n"
      "    s = a + b;\n"
      "  endtask\n"
      "endclass\n"
      "module m;\n"
      "  logic [16:0] sumB;\n"
      "  initial begin\n"
      "    C c;\n"
      "    c = new;\n"
      "    c.add(16'hFFFF, 16'h0001, sumB);\n"
      "  end\n"
      "endmodule\n",
      f, "sumB");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x10000u);
}

TEST(AdditionBitLength, NarrowerLhsEvaluatesAtTheWidestOperand) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [15:0] a, b;\n"
      "  logic [7:0] high;\n"
      "  initial begin\n"
      "    a = 16'h1200;\n"
      "    b = 16'h0300;\n"
      "    high = (a + b) >> 8;\n"
      "  end\n"
      "endmodule\n",
      f, "high");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x15u);
}

}  // namespace
