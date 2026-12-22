#include <gtest/gtest.h>

#include "elaborator/type_eval.h"
#include "fixture_elaborator.h"
#include "fixture_simulator.h"
#include "helpers_param_value.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(TwoStateAndFourState, FourStateTypes) {
  EXPECT_TRUE(Is4stateType(DataTypeKind::kLogic));
  EXPECT_TRUE(Is4stateType(DataTypeKind::kReg));
  EXPECT_TRUE(Is4stateType(DataTypeKind::kInteger));
  EXPECT_TRUE(Is4stateType(DataTypeKind::kTime));
}

TEST(TwoStateAndFourState, TwoStateTypes) {
  EXPECT_FALSE(Is4stateType(DataTypeKind::kBit));
  EXPECT_FALSE(Is4stateType(DataTypeKind::kByte));
  EXPECT_FALSE(Is4stateType(DataTypeKind::kShortint));
  EXPECT_FALSE(Is4stateType(DataTypeKind::kInt));
  EXPECT_FALSE(Is4stateType(DataTypeKind::kLongint));
}

TEST(TwoStateAndFourState, TwoStateIntStoresFullWidth) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int val;\n"
      "  initial begin\n"
      "    val = 32'hDEADBEEF;\n"
      "  end\n"
      "endmodule\n",
      f, "val");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 32u);
  EXPECT_EQ(var->value.ToUint64(), 0xDEADBEEFu);
}

TEST(TwoStateAndFourState, LogicAndRegMatchAsSameType) {
  DataType logic_t;
  logic_t.kind = DataTypeKind::kLogic;
  DataType reg_t;
  reg_t.kind = DataTypeKind::kReg;
  EXPECT_TRUE(TypesMatch(logic_t, reg_t));
  EXPECT_TRUE(TypesMatch(reg_t, logic_t));
  EXPECT_TRUE(TypesEquivalent(logic_t, reg_t));
}

TEST(TwoStateAndFourState, LogicAndRegElaborateIdentically) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  reg [7:0] b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 2u);
  EXPECT_EQ(mod->variables[0].width, mod->variables[1].width);
  EXPECT_EQ(mod->variables[0].is_4state, mod->variables[1].is_4state);
  EXPECT_EQ(mod->variables[0].is_signed, mod->variables[1].is_signed);
}

TEST(TwoStateAndFourState, ATwoStateConstantReadsUnknownDigitsAsZeros) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter bit [7:0] A = 8'b1X1Z;\n"
      "  parameter bit [7:0] B = 8'h?5;\n"
      "  parameter bit [7:0] C = 8'b1x1z;\n"
      "  parameter bit signed [7:0] D = 8'Sb1111_XX11;\n"
      "  parameter int E = 32'dZ;\n"
      "  parameter bit [7:0] F = 77;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "A"), 10);
  EXPECT_EQ(ParamValue(design, "B"), 5);
  EXPECT_EQ(ParamValue(design, "C"), 10);
  EXPECT_EQ(ParamValue(design, "D"), -13);
  EXPECT_EQ(ParamValue(design, "E"), 0);
  EXPECT_EQ(ParamValue(design, "F"), 77);
}

}  // namespace
