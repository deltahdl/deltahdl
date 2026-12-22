#include <gtest/gtest.h>

#include <cstdint>
#include <optional>

#include "elaborator/const_eval.h"
#include "fixture_elaborator.h"
#include "fixture_evaluator.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ConstEval, Logical) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("1 && 1", f)), 1);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("1 && 0", f)), 0);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("0 || 1", f)), 1);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("0 || 0", f)), 0);
}

TEST(ConstEval, Unary) {
  EvalFixture f;
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("-5", f)), -5);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("!0", f)), 1);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("!5", f)), 0);
}

TEST(ConstEval, LogicalOverParameters) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  parameter int A = 237;\n"
      "  parameter int B = 0;\n"
      "  localparam bit R_AND = A && B;\n"
      "  localparam bit R_OR = A || B;\n"
      "  logic y_and, y_or;\n"
      "  initial begin\n"
      "    y_and = R_AND;\n"
      "    y_or = R_OR;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* y_and = f.ctx.FindVariable("y_and");
  auto* y_or = f.ctx.FindVariable("y_or");
  ASSERT_NE(y_and, nullptr);
  ASSERT_NE(y_or, nullptr);
  EXPECT_EQ(y_and->value.ToUint64(), 0u);
  EXPECT_EQ(y_or->value.ToUint64(), 1u);
}

TEST(ConstEval, LogicalNotOverLocalparam) {
  SimFixture f;
  auto* y = RunAndFindVar(
      "module t;\n"
      "  localparam int P = 5;\n"
      "  localparam bit R = !P;\n"
      "  logic y;\n"
      "  initial y = R;\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->value.ToUint64(), 0u);
}

TEST(OperatorElaboration, UnaryLogicalNotElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic x, a;\n"
      "  initial x = !a;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinaryImplicationElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic x;\n"
      "  initial x = (1'b0 -> 1'b1);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinaryEquivalenceElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic x;\n"
      "  initial x = (1'b1 <-> 1'b1);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinaryLogicalAndElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic x, a, b;\n"
      "  initial x = a && b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(OperatorElaboration, BinaryLogicalOrElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic x, a, b;\n"
      "  initial x = a || b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(LogicalOperatorElaboration, DecidedLogicalOperatorsFoldPastTheSecond) {
  EvalFixture f;
  ScopeMap scope = {{"N", 0}};
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("N == 0 || 16 / N > 1", f), scope), 1);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("N != 0 && 16 / N > 1", f), scope), 0);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("N != 0 -> 16 / N > 1", f), scope), 1);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("N == 0 && 16 / N > 1", f), scope),
            std::nullopt);
  EXPECT_EQ(ConstEvalInt(ParseExprFrom("U || 1", f), scope), std::nullopt);
}

TEST(LogicalOperatorElaboration, DecidedOrInGenerateConditionSelects) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t #(parameter int N = 0);\n"
      "  if (N == 0 || 16 / N > 1) begin : g_a\n"
      "    logic x;\n"
      "  end else begin : g_b\n"
      "    logic y;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

struct LogicalCase {
  const char* expr;
  std::optional<int64_t> value;
};

TEST(LogicalOperatorElaboration, ImplicationAndEquivalenceFold) {
  EvalFixture f;
  const LogicalCase kCases[] = {
      {"2 -> 4", 1},  {"2 -> 0", 0},  {"0 -> 4", 1},  {"0 -> 0", 1},
      {"2 <-> 4", 1}, {"2 <-> 0", 0}, {"0 <-> 4", 0}, {"0 <-> 0", 1},
  };
  for (const auto& c : kCases) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(c.expr, f)), c.value) << c.expr;
  }
}

TEST(LogicalOperatorElaboration, AnUndecidedConnectiveNeedsItsSecondOperand) {
  EvalFixture f;
  const ScopeMap kScope;
  for (const char* expr :
       {"1 && U", "0 || U", "1 -> U", "1 <-> U", "0 <-> U", "U <-> 1"}) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(expr, f), kScope), std::nullopt)
        << expr;
  }
}

TEST(LogicalOperatorElaboration, ConnectivesReadABitAboveTheLowest64) {
  EvalFixture f;
  const LogicalCase kCases[] = {
      {"128'h1_0000_0000_0000_0000 && 128'h1_0000_0000_0000_0000", 1},
      {"128'h1_0000_0000_0000_0000 && 128'h0", 0},
      {"128'h0 && 128'h1_0000_0000_0000_0000", 0},
      {"128'h0 || 128'h1_0000_0000_0000_0000", 1},
      {"128'h1_0000_0000_0000_0000 || 128'h0", 1},
      {"128'h0 || 128'h0", 0},
      {"128'h1_0000_0000_0000_0000 -> 128'h0", 0},
      {"1 -> 128'h1_0000_0000_0000_0000", 1},
      {"128'h1_0000_0000_0000_0000 <-> 128'h0", 0},
      {"128'h1_0000_0000_0000_0000 <-> 1", 1},
      {"128'h0 <-> 128'h0", 1},
  };
  for (const auto& c : kCases) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(c.expr, f)), c.value) << c.expr;
  }
}

TEST(LogicalOperatorElaboration, NegationReadsEveryWordOfItsOperand) {
  EvalFixture f;
  const LogicalCase kCases[] = {
      {"!192'h1_0000_0000_0000_0000_0000_0000_0000_0000", 0},
      {"!128'h1_0000_0000_0000_0000", 0},
      {"!192'h0", 1},
  };
  for (const auto& c : kCases) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(c.expr, f)), c.value) << c.expr;
  }
}

}  // namespace
