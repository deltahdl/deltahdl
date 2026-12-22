#include <gtest/gtest.h>

#include <cstdint>

#include "elaborator/const_eval.h"
#include "fixture_evaluator.h"
#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ConstEval, Comparison) {
  EvalFixture f;
  struct Case {
    const char* expr;
    int64_t expected;
  };
  const Case kCases[] = {
      {"3 < 5", 1},  {"5 < 3", 0},  {"5 > 3", 1},  {"3 >= 3", 1},
      {"3 <= 3", 1}, {"3 == 3", 1}, {"3 != 4", 1},
  };
  for (const auto& c : kCases) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(c.expr, f)), c.expected) << c.expr;
  }
}

TEST(ConstEval, RelationalFalseResults) {
  EvalFixture f;
  struct Case {
    const char* expr;
    int64_t expected;
  };
  const Case kCases[] = {
      {"3 > 5", 0},
      {"3 >= 5", 0},
      {"5 <= 3", 0},
      {"5 < 3", 0},
  };
  for (const auto& c : kCases) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(c.expr, f)), c.expected) << c.expr;
  }
}

TEST(ConstEval, RelationalOverParameters) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  parameter int P = 3;\n"
      "  parameter int Q = 5;\n"
      "  localparam bit LT = (P < Q);\n"
      "  logic r;\n"
      "  initial r = LT;\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ConstEval, RelationalOverLocalparams) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  localparam int P = 7;\n"
      "  localparam int Q = 2;\n"
      "  localparam bit GT = (P > Q);\n"
      "  logic r;\n"
      "  initial r = GT;\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(AlwaysCombBasicSim, AlwaysCombComparison) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  logic result;\n"
      "  initial begin\n"
      "    a = 8'd10;\n"
      "    b = 8'd5;\n"
      "  end\n"
      "  always_comb begin\n"
      "    result = (a > b);\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ConstEval, RelationalOver64BitsReadsTheHighWord) {
  EvalFixture f;
  struct Case {
    const char* expr;
    int64_t expected;
  };
  const Case kCases[] = {
      {"128'h1_0000_0000_0000_0000 > 128'h1", 1},
      {"128'h1 > 128'h1_0000_0000_0000_0000", 0},
      {"128'h1_0000_0000_0000_0000 > 128'h1_0000_0000_0000_0000", 0},
      {"128'h1 <= 128'h1_0000_0000_0000_0000", 1},
      {"128'h1_0000_0000_0000_0000 <= 128'h1_0000_0000_0000_0000", 1},
      {"128'h1_0000_0000_0000_0000 <= 128'h1", 0},
      {"128'h1 < 128'h1_0000_0000_0000_0000", 1},
      {"128'h1_0000_0000_0000_0000 >= 128'h1", 1},
  };
  for (const auto& c : kCases) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(c.expr, f)), c.expected) << c.expr;
  }
}

TEST(ConstEval, RelationalOver64BitsComparesSignedValues) {
  EvalFixture f;
  struct Case {
    const char* expr;
    int64_t expected;
  };
  const Case kCases[] = {
      {"128'sd5 < -128'sd3", 0}, {"-128'sd3 < 128'sd5", 1},
      {"128'sd5 > -128'sd3", 1}, {"-128'sd5 < -128'sd3", 1},
      {"128'sd5 <= 128'sd7", 1}, {"128'sd5 > 8'shFF", 1},
      {"128'd5 > 8'shFF", 0},
  };
  for (const auto& c : kCases) {
    EXPECT_EQ(ConstEvalInt(ParseExprFrom(c.expr, f)), c.expected) << c.expr;
  }
}

}  // namespace
