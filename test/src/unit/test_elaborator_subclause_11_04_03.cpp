#include <gtest/gtest.h>

#include <cstdint>
#include <optional>
#include <string>

#include "elaborator/const_eval.h"
#include "fixture_elaborator.h"
#include "fixture_evaluator.h"

using namespace delta;

namespace {

TEST(ConstEval, Arithmetic) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("3 + 4", f)), 7);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("10 - 3", f)), 7);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("6 * 7", f)), 42);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("15 / 3", f)), 5);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("17 % 5", f)), 2);
}

TEST(ConstEval, DivisionByZero) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("5 / 0", f)), std::nullopt);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("5 % 0", f)), std::nullopt);
}

TEST(ConstEval, Power) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("2 ** 10", f)), 1024);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("3 ** 0", f)), 1);
}

TEST(ConstEval, ZeroPowerZero) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("0 ** 0", f)), 1);
}

TEST(ConstEval, NegativeIntegerDivisionTruncatesTowardZero) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("-7 / 2", f)), -3);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("7 / -2", f)), -3);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("-7 % 2", f)), -1);
}

TEST(ConstEval, ZeroPowerNegative) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("0 ** -1", f)), std::nullopt);
}

TEST(ConstEval, IntegralPowerNegativeExponentTable) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("2 ** -1", f)), 0);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("(-2) ** -1", f)), 0);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("1 ** -5", f)), 1);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("(-1) ** -3", f)), -1);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("(-1) ** -2", f)), 1);
}

TEST(ConstEval, IntegralPowerNegativeBasePositiveExponent) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("(-2) ** 3", f)), -8);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("(-1) ** 3", f)), -1);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("(-1) ** 2", f)), 1);
}

TEST(OperatorElaboration, UnaryPlusElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, a;\n"
      "  initial x = +a;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, UnaryMinusElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, a;\n"
      "  initial x = -a;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinarySubElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd30 - 8'd12;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinaryMulElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd7 * 8'd6;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinaryAddElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd3 + 8'd4;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinaryDivElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd20 / 8'd4;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinaryModElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd17 % 8'd5;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinaryPowerElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd2 ** 8'd3;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, ParameterOperandDivisionAndModulus) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter int A = -7;\n"
      "  parameter int B = 2;\n"
      "  localparam int Q = A / B;\n"
      "  localparam int R = A % B;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  bool saw_q = false, saw_r = false;
  for (auto& p : design->top_modules[0]->params) {
    if (p.name == "Q") {
      saw_q = true;
      EXPECT_EQ(p.resolved_value, -3);
    }
    if (p.name == "R") {
      saw_r = true;
      EXPECT_EQ(p.resolved_value, -1);
    }
  }
  EXPECT_TRUE(saw_q);
  EXPECT_TRUE(saw_r);
}

TEST(OperatorElaboration, LocalparamOperandPower) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  localparam int BASE = 3;\n"
      "  localparam int EXP = 4;\n"
      "  localparam int P = BASE ** EXP;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  bool saw_p = false;
  for (auto& p : design->top_modules[0]->params) {
    if (p.name == "P") {
      saw_p = true;
      EXPECT_EQ(p.resolved_value, 81);
    }
  }
  EXPECT_TRUE(saw_p);
}

TEST(OperatorElaboration, GenvarOperandControlsGenerateUnroll) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top();\n"
      "  genvar i;\n"
      "  generate\n"
      "    for (i = 1; i * i <= 9; i = i + 1) begin\n"
      "      logic [7:0] v;\n"
      "    end\n"
      "  endgenerate\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(design->top_modules[0]->variables.size(), 3u);
}

TEST(ConstEvalReal, SubtractReals) {
  EvalFixture f;
  auto* e = ParseExprFrom("5.0 - 2.0", f);
  auto val = ConstEvalReal(e, {});
  ASSERT_TRUE(val.has_value());
  EXPECT_DOUBLE_EQ(val.value_or(0.0), 3.0);
}

TEST(ConstEvalReal, DivideReals) {
  EvalFixture f;
  auto* e = ParseExprFrom("7.0 / 2.0", f);
  auto val = ConstEvalReal(e, {});
  ASSERT_TRUE(val.has_value());
  EXPECT_DOUBLE_EQ(val.value_or(0.0), 3.5);
}

TEST(ConstEvalReal, PowerReals) {
  EvalFixture f;
  auto* e = ParseExprFrom("9.0 ** 0.5", f);
  auto val = ConstEvalReal(e, {});
  ASSERT_TRUE(val.has_value());
  EXPECT_NEAR(val.value_or(0.0), 3.0, 1e-9);
}

TEST(ConstEvalReal, UnaryMinusOnReal) {
  EvalFixture f;
  auto* e = ParseExprFrom("-3.14", f);
  auto val = ConstEvalReal(e, {});
  ASSERT_TRUE(val.has_value());
  EXPECT_NEAR(val.value_or(0.0), -3.14, 1e-6);
}

TEST(ConstEvalReal, BinaryAddReals) {
  EvalFixture f;
  auto* e = ParseExprFrom("1.5 + 2.5", f);
  auto val = ConstEvalReal(e, {});
  ASSERT_TRUE(val.has_value());
  EXPECT_DOUBLE_EQ(val.value_or(0.0), 4.0);
}

TEST(ConstEvalReal, BinaryMulReals) {
  EvalFixture f;
  auto* e = ParseExprFrom("2.0 * 3.0", f);
  auto val = ConstEvalReal(e, {});
  ASSERT_TRUE(val.has_value());
  EXPECT_DOUBLE_EQ(val.value_or(0.0), 6.0);
}

TEST(ArithmeticOperatorElaboration, MostNegativeDividedByMinusOneWraps) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("64'sh8000_0000_0000_0000 / -1", f)),
            INT64_MIN);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("64'sh8000_0000_0000_0000 % -1", f)), 0);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("-7 / -1", f)), 7);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("-7 % -1", f)), 0);
}

TEST(ConstEval, ArithmeticOver64BitsExtendsTheNarrowerOperand) {
  EvalFixture f;
  struct Case {
    const char* expr;
    int64_t expected;
  };
  const Case kCases[] = {
      {"(128'sd1 + 8'shFF) == 128'sd0", 1},
      {"(128'd1 + 8'shFF) == 128'h100", 1},
      {"(128'sd0 - 8'shFF) == 128'sd1", 1},
      {"(128'sd2 * 8'shFF) == -128'sd2", 1},
      {"(128'd2 * 8'shFF) == 128'h1FE", 1},
      {"(-128'sd6 / 8'shFE) == 128'sd3", 1},
      {"(128'd6 / 8'shFE) == 128'd0", 1},
  };
  for (const auto& c : kCases) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(c.expr, f)), c.expected) << c.expr;
  }
}

TEST(ConstEval, AnUnsignedAllOnesBaseToANegativePowerIsZero) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("4'd15 ** -1", f)), 0);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("4'sd15 ** -1", f)), -1);
}

TEST(ConstEval, ADivisorThatIsZeroOnlyAtTheContextWidthHasNoValue) {
  EvalFixture f;
  const std::string kQuotient = "4'd7 / (4'd1 - ((4'd15 + 4'd1) >> 4))";
  EXPECT_EQ(ConstEvalInt(ParseExprFrom(kQuotient, f)), 7);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("8'd1 + " + kQuotient, f)),
            std::nullopt);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom(kQuotient + " + 8'd1", f)),
            std::nullopt);
}

}  // namespace
