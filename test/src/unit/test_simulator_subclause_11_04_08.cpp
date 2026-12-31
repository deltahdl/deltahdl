#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "builders_ast.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_operand_sweep.h"
#include "lexer/token.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(BitwiseTruthTable, Logic4WordNot) {
  Logic4Word zero = {0, 0};
  Logic4Word one = {1, 0};
  Logic4Word x_val = {0, 1};

  auto r1 = Logic4Not(zero);
  EXPECT_EQ(r1.aval, ~uint64_t(0));
  EXPECT_EQ(r1.bval, 0);

  auto r2 = Logic4Not(one);
  EXPECT_EQ(r2.aval, ~uint64_t(1));
  EXPECT_EQ(r2.bval, 0);

  auto r3 = Logic4Not(x_val);
  EXPECT_NE(r3.bval, 0);
}

TEST(BitwiseEval, BinaryXnorBasic) {
  SimFixture f;

  auto* a = f.ctx.CreateVariable("xa", 4);
  a->value = MakeLogic4VecVal(f.arena, 4, 0b1100);
  auto* b = f.ctx.CreateVariable("xb", 4);
  b->value = MakeLogic4VecVal(f.arena, 4, 0b1010);

  auto* expr = MakeBinary(f.arena, TokenKind::kTildeCaret,
                          MakeId(f.arena, "xa"), MakeId(f.arena, "xb"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 4u);
  EXPECT_EQ(result.ToUint64(), 0b1001u);
}

TEST(BitwiseEval, BinaryXnorWithX) {
  SimFixture f;

  auto* a = f.ctx.CreateVariable("za", 4);
  a->value = MakeLogic4Vec(f.arena, 4);
  a->value.words[0].aval = 0b1100;
  a->value.words[0].bval = 0b0100;

  auto* b = f.ctx.CreateVariable("zb", 4);
  b->value = MakeLogic4VecVal(f.arena, 4, 0b1010);

  auto* expr = MakeBinary(f.arena, TokenKind::kTildeCaret,
                          MakeId(f.arena, "za"), MakeId(f.arena, "zb"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 4u);
  EXPECT_EQ(result.words[0].aval, 0b1101u);
  EXPECT_EQ(result.words[0].bval, 0b0100u);
}

TEST(OperatorSim, UnaryBitwiseNot) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin x = 8'h0F; x = ~x; end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64() & 0xFFu, 0xF0u);
}

TEST(OperatorSim, BinaryBitwiseAnd) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'hF0 & 8'h3C;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x30u);
}

TEST(OperatorSim, BinaryBitwiseOr) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'hF0 | 8'h0F;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xFFu);
}

TEST(OperatorSim, BinaryBitwiseXor) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'hFF ^ 8'h0F;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xF0u);
}

TEST(OperatorSim, BinaryBitwiseXnor) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'hFF ^~ 8'h0F;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x0Fu);
}

TEST(BitwiseTruthTable, Logic4WordNotWithZ) {
  Logic4Word z_val = {1, 1};

  auto r = Logic4Not(z_val);
  EXPECT_NE(r.bval, 0u);
}

TEST(BitwiseEval, BinaryAndBothSignedYieldsSigned) {
  SimFixture f;
  MakeSignedVarAdv(f, "sa", 8, 0xFF);
  MakeSignedVarAdv(f, "sb", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kAmp, MakeId(f.arena, "sa"),
                          MakeId(f.arena, "sb"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0x0Fu);
  EXPECT_TRUE(result.is_signed);
}

TEST(BitwiseEval, BinaryAndMixedSignYieldsUnsigned) {
  SimFixture f;
  MakeSignedVarAdv(f, "sa", 8, 0xFF);
  MakeVar(f, "ub", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kAmp, MakeId(f.arena, "sa"),
                          MakeId(f.arena, "ub"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0x0Fu);
  EXPECT_FALSE(result.is_signed);
}

TEST(BitwiseEval, BinaryOrBothSignedYieldsSigned) {
  SimFixture f;
  MakeSignedVarAdv(f, "sa", 8, 0xF0);
  MakeSignedVarAdv(f, "sb", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kPipe, MakeId(f.arena, "sa"),
                          MakeId(f.arena, "sb"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0xFFu);
  EXPECT_TRUE(result.is_signed);
}

TEST(BitwiseEval, BinaryOrMixedSignYieldsUnsigned) {
  SimFixture f;
  MakeSignedVarAdv(f, "sa", 8, 0xF0);
  MakeVar(f, "ub", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kPipe, MakeId(f.arena, "sa"),
                          MakeId(f.arena, "ub"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0xFFu);
  EXPECT_FALSE(result.is_signed);
}

TEST(BitwiseEval, BinaryXorBothSignedYieldsSigned) {
  SimFixture f;
  MakeSignedVarAdv(f, "sa", 8, 0xFF);
  MakeSignedVarAdv(f, "sb", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kCaret, MakeId(f.arena, "sa"),
                          MakeId(f.arena, "sb"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0xF0u);
  EXPECT_TRUE(result.is_signed);
}

TEST(BitwiseEval, BinaryXorMixedSignYieldsUnsigned) {
  SimFixture f;
  MakeSignedVarAdv(f, "sa", 8, 0xFF);
  MakeVar(f, "ub", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kCaret, MakeId(f.arena, "sa"),
                          MakeId(f.arena, "ub"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0xF0u);
  EXPECT_FALSE(result.is_signed);
}

TEST(BitwiseEval, BinaryXnorBothSignedYieldsSigned) {
  SimFixture f;
  MakeSignedVarAdv(f, "sa", 4, 0b1100);
  MakeSignedVarAdv(f, "sb", 4, 0b1010);
  auto* expr = MakeBinary(f.arena, TokenKind::kTildeCaret,
                          MakeId(f.arena, "sa"), MakeId(f.arena, "sb"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0b1001u);
  EXPECT_TRUE(result.is_signed);
}

TEST(BitwiseEval, BinaryXnorMixedSignYieldsUnsigned) {
  SimFixture f;
  MakeSignedVarAdv(f, "sa", 4, 0b1100);
  MakeVar(f, "ub", 4, 0b1010);
  auto* expr = MakeBinary(f.arena, TokenKind::kTildeCaret,
                          MakeId(f.arena, "sa"), MakeId(f.arena, "ub"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0b1001u);
  EXPECT_FALSE(result.is_signed);
}

TEST(OperatorSim, UnaryBitwiseNotSignedOperandResultIsSignedFromSource) {
  SimFixture f;
  auto* y = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] a;\n"
      "  logic [7:0] y;\n"
      "  initial begin\n"
      "    a = 4'b0001;\n"
      "    y = (~a) < 0;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->value.ToUint64() & 0xFFu, 1u);
}

TEST(OperatorSim, UnaryBitwiseNotUnsignedOperandResultIsUnsignedFromSource) {
  SimFixture f;
  auto* y = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a;\n"
      "  logic [7:0] y;\n"
      "  initial begin\n"
      "    a = 4'b0001;\n"
      "    y = (~a) < 0;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->value.ToUint64() & 0xFFu, 0u);
}

TEST(OperatorSim, UnaryBitwiseNotExtendsUnsignedOperandBeforeInverting) {
  SimFixture f;
  auto* y = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a;\n"
      "  logic [7:0] y;\n"
      "  initial begin\n"
      "    a = 4'b0001;\n"
      "    y = ~a;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->value.ToUint64() & 0xFFu, 0xFEu);
}

TEST(OperatorSim, BinaryBitwiseBothSignedSignExtendsSmallerFromSource) {
  SimFixture f;
  auto* y = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] narrow;\n"
      "  logic signed [7:0] wide;\n"
      "  logic [7:0] y;\n"
      "  initial begin\n"
      "    narrow = 4'b1111;\n"
      "    wide = 8'h00;\n"
      "    y = narrow | wide;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->value.ToUint64() & 0xFFu, 0xFFu);
}

TEST(OperatorSim, BinaryBitwiseMixedSignZeroExtendsSmallerFromSource) {
  SimFixture f;
  auto* y = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] narrow;\n"
      "  logic [7:0] wide;\n"
      "  logic [7:0] y;\n"
      "  initial begin\n"
      "    narrow = 4'b1111;\n"
      "    wide = 8'h00;\n"
      "    y = narrow | wide;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->value.ToUint64() & 0xFFu, 0x0Fu);
}

TEST(OperatorSim, BinaryBitwiseBothUnsignedZeroExtendsSmallerFromSource) {
  SimFixture f;
  auto* y = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] narrow;\n"
      "  logic [7:0] wide;\n"
      "  logic [7:0] y;\n"
      "  initial begin\n"
      "    narrow = 4'b1111;\n"
      "    wide = 8'h00;\n"
      "    y = narrow | wide;\n"
      "  end\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->value.ToUint64() & 0xFFu, 0x0Fu);
}

TEST(BitwiseEval, UnaryNotMasksTopWord) {
  SimFixture f;
  MakeVar(f, "v", 4, 0x0);
  auto* expr = MakeUnary(f.arena, TokenKind::kTilde, MakeId(f.arena, "v"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 4u);

  EXPECT_EQ(result.ToUint64(), 0xFu);
  EXPECT_EQ(result.words[0].bval, 0u);
}

constexpr Logic4Word kFour[4] = {
    {0, 0},
    {1, 0},
    {0, 1},
    {1, 1},
};
constexpr Logic4Word kOut0 = {0, 0};
constexpr Logic4Word kOut1 = {1, 0};
constexpr Logic4Word kOutX = {1, 1};

TEST(BitwiseTruthTable, BinaryAndAllCells) {
  const Logic4Word kExpected[4][4] = {
      {kOut0, kOut0, kOut0, kOut0},
      {kOut0, kOut1, kOutX, kOutX},
      {kOut0, kOutX, kOutX, kOutX},
      {kOut0, kOutX, kOutX, kOutX},
  };
  for (int i = 0; i < 4; ++i) {
    for (int j = 0; j < 4; ++j) {
      auto r = Logic4And(kFour[i], kFour[j]);
      EXPECT_EQ(r.aval & 1u, kExpected[i][j].aval)
          << "row=" << i << " col=" << j;
      EXPECT_EQ(r.bval & 1u, kExpected[i][j].bval)
          << "row=" << i << " col=" << j;
    }
  }
}

TEST(BitwiseTruthTable, BinaryOrAllCells) {
  const Logic4Word kExpected[4][4] = {
      {kOut0, kOut1, kOutX, kOutX},
      {kOut1, kOut1, kOut1, kOut1},
      {kOutX, kOut1, kOutX, kOutX},
      {kOutX, kOut1, kOutX, kOutX},
  };
  for (int i = 0; i < 4; ++i) {
    for (int j = 0; j < 4; ++j) {
      auto r = Logic4Or(kFour[i], kFour[j]);
      EXPECT_EQ(r.aval & 1u, kExpected[i][j].aval)
          << "row=" << i << " col=" << j;
      EXPECT_EQ(r.bval & 1u, kExpected[i][j].bval)
          << "row=" << i << " col=" << j;
    }
  }
}

TEST(BitwiseTruthTable, BinaryXorAllCells) {
  const Logic4Word kExpected[4][4] = {
      {kOut0, kOut1, kOutX, kOutX},
      {kOut1, kOut0, kOutX, kOutX},
      {kOutX, kOutX, kOutX, kOutX},
      {kOutX, kOutX, kOutX, kOutX},
  };
  for (int i = 0; i < 4; ++i) {
    for (int j = 0; j < 4; ++j) {
      auto r = Logic4Xor(kFour[i], kFour[j]);
      EXPECT_EQ(r.aval & 1u, kExpected[i][j].aval)
          << "row=" << i << " col=" << j;
      EXPECT_EQ(r.bval & 1u, kExpected[i][j].bval)
          << "row=" << i << " col=" << j;
    }
  }
}

TEST(BitwiseTruthTable, BinaryXnorAllCells) {
  const Logic4Word kExpected[4][4] = {
      {kOut1, kOut0, kOutX, kOutX},
      {kOut0, kOut1, kOutX, kOutX},
      {kOutX, kOutX, kOutX, kOutX},
      {kOutX, kOutX, kOutX, kOutX},
  };
  for (int i = 0; i < 4; ++i) {
    for (int j = 0; j < 4; ++j) {
      auto r = Logic4Not(Logic4Xor(kFour[i], kFour[j]));
      EXPECT_EQ(r.aval & 1u, kExpected[i][j].aval)
          << "row=" << i << " col=" << j;
      EXPECT_EQ(r.bval & 1u, kExpected[i][j].bval)
          << "row=" << i << " col=" << j;
    }
  }
}

TEST(BitwiseEval, BinaryAndBothUnsignedYieldsUnsigned) {
  SimFixture f;
  MakeVar(f, "ua", 8, 0xFF);
  MakeVar(f, "ub", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kAmp, MakeId(f.arena, "ua"),
                          MakeId(f.arena, "ub"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0x0Fu);
  EXPECT_FALSE(result.is_signed);
}

TEST(BitwiseEval, BinaryOrBothUnsignedYieldsUnsigned) {
  SimFixture f;
  MakeVar(f, "ua", 8, 0xF0);
  MakeVar(f, "ub", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kPipe, MakeId(f.arena, "ua"),
                          MakeId(f.arena, "ub"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0xFFu);
  EXPECT_FALSE(result.is_signed);
}

TEST(BitwiseEval, BinaryXorBothUnsignedYieldsUnsigned) {
  SimFixture f;
  MakeVar(f, "ua", 8, 0xFF);
  MakeVar(f, "ub", 8, 0x0F);
  auto* expr = MakeBinary(f.arena, TokenKind::kCaret, MakeId(f.arena, "ua"),
                          MakeId(f.arena, "ub"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0xF0u);
  EXPECT_FALSE(result.is_signed);
}

TEST(BitwiseEval, BinaryXnorBothUnsignedYieldsUnsigned) {
  SimFixture f;
  MakeVar(f, "ua", 4, 0b1100);
  MakeVar(f, "ub", 4, 0b1010);
  auto* expr = MakeBinary(f.arena, TokenKind::kTildeCaret,
                          MakeId(f.arena, "ua"), MakeId(f.arena, "ub"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 0b1001u);
  EXPECT_FALSE(result.is_signed);
}

TEST(BitwiseOperatorSim, SignedOperandsOfEqualWidthAreSignExtended) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic signed [3:0] a = -1, b = -1;\n"
                       "  logic [3:0] u = 4'hf;\n"
                       "  logic signed [7:0] r, q;\n"
                       "  initial begin\n"
                       "    r = a & b;\n"
                       "    q = a & u;\n"
                       "    $display(\"%h %h\", r, q);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "ff 0f\n");
}

TEST(BitwiseOperatorSim, EachOperatorCombinesEveryPairInAnAssignment) {
  constexpr std::string_view kPair = "logic [3:0] a, b";
  ExpectAssignSweep(kPair, "a & b", 16,
                    [](uint64_t a, uint64_t b) { return a & b; });
  ExpectAssignSweep(kPair, "a | b", 16,
                    [](uint64_t a, uint64_t b) { return a | b; });
  ExpectAssignSweep(kPair, "a ^ b", 16,
                    [](uint64_t a, uint64_t b) { return a ^ b; });
  for (const char* xnor : {"a ^~ b", "a ~^ b"})
    ExpectAssignSweep(kPair, xnor, 16,
                      [](uint64_t a, uint64_t b) { return ~(a ^ b) & 0xFU; });
  ExpectAssignSweep(kPair, "~a", 1,
                    [](uint64_t a, uint64_t) { return ~a & 0xFU; });
}

}  // namespace
