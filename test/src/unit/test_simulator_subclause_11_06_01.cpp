#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "builders_ast.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_scheduler.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(ExpressionBitLength, TernaryWidthFromBranches) {
  SimFixture f;

  auto* cond = f.ctx.CreateVariable("tc", 1);
  cond->value = MakeLogic4VecVal(f.arena, 1, 1);
  auto* tv = f.ctx.CreateVariable("tv", 8);
  tv->value = MakeLogic4VecVal(f.arena, 8, 0xFF);
  auto* fv = f.ctx.CreateVariable("fv", 4);
  fv->value = MakeLogic4VecVal(f.arena, 4, 0xA);
  auto* tern = f.arena.Create<Expr>();
  tern->kind = ExprKind::kTernary;
  tern->condition = MakeId(f.arena, "tc");
  tern->true_expr = MakeId(f.arena, "tv");
  tern->false_expr = MakeId(f.arena, "fv");
  auto result = EvalExpr(tern, f.ctx, f.arena);

  EXPECT_EQ(result.width, 8u);
  EXPECT_EQ(result.ToUint64(), 0xFFu);
}

TEST(ExpressionBitLength, AssignmentContextWidthSameSize) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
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

TEST(ExpressionBitLength, CastingSetsContextWidth) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] a, b;\n"
      "  logic [15:0] answer;\n"
      "  initial begin\n"
      "    a = 16'hFFFF;\n"
      "    b = 16'h0001;\n"
      "    answer = (a + b + 0) >> 1;\n"
      "  end\n"
      "endmodule\n",
      f, "answer");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x8000u);
}

TEST(ExpressionBitLength, CastWidensIntermediateValue) {
  SimFixture f;
  MakeVar(f, "x", 4, 0xF);

  auto* cast = f.arena.Create<Expr>();
  cast->kind = ExprKind::kCast;
  cast->text = "int";
  cast->lhs = MakeId(f.arena, "x");

  auto result = EvalExpr(cast, f.ctx, f.arena);
  EXPECT_EQ(result.width, 32u);
  EXPECT_EQ(result.ToUint64(), 0xFu);
}

TEST(ExpressionBitLength, CastWidensOperandPreservesCarry) {
  SimFixture f;
  MakeVar(f, "a", 4, 0xF);
  MakeVar(f, "b", 4, 1);

  auto* cast = f.arena.Create<Expr>();
  cast->kind = ExprKind::kCast;
  cast->text = "int";
  cast->lhs = MakeId(f.arena, "a");

  auto* add = MakeBinary(f.arena, TokenKind::kPlus, cast, MakeId(f.arena, "b"));

  auto result = EvalExpr(add, f.ctx, f.arena);

  EXPECT_EQ(result.ToUint64(), 0x10u);
  EXPECT_EQ(result.width, 32u);
}

TEST(ExpressionBitLength, ShiftWidthIsLhsWidth) {
  SimFixture f;
  MakeVar(f, "sv", 8, 0xFF);
  MakeVar(f, "sh", 16, 2);

  for (TokenKind op : {TokenKind::kLtLt, TokenKind::kGtGt, TokenKind::kLtLtLt,
                       TokenKind::kGtGtGt}) {
    auto* expr =
        MakeBinary(f.arena, op, MakeId(f.arena, "sv"), MakeId(f.arena, "sh"));
    auto result = EvalExpr(expr, f.ctx, f.arena);
    EXPECT_EQ(result.width, 8u);
  }
}

TEST(ExpressionBitLength, PowerWidthIsBaseWidth) {
  SimFixture f;
  MakeVar(f, "base", 8, 3);
  MakeVar(f, "exp", 16, 2);
  auto* expr = MakeBinary(f.arena, TokenKind::kPower, MakeId(f.arena, "base"),
                          MakeId(f.arena, "exp"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 8u);
  EXPECT_EQ(result.ToUint64(), 9u);
}

TEST(ExpressionBitLength, ReductionOpsProduceOneBit) {
  SimFixture f;
  MakeVar(f, "rv", 8, 0xFF);

  for (TokenKind op : {TokenKind::kAmp, TokenKind::kTildeAmp, TokenKind::kPipe,
                       TokenKind::kTildePipe, TokenKind::kCaret,
                       TokenKind::kTildeCaret, TokenKind::kCaretTilde}) {
    auto* expr = MakeUnary(f.arena, op, MakeId(f.arena, "rv"));
    auto result = EvalExpr(expr, f.ctx, f.arena);
    EXPECT_EQ(result.width, 1u);
  }
}

TEST(ExpressionBitLength, LogicalNotProducesOneBit) {
  SimFixture f;
  MakeVar(f, "nv", 16, 0);
  auto* expr = MakeUnary(f.arena, TokenKind::kBang, MakeId(f.arena, "nv"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 1u);
  EXPECT_EQ(result.ToUint64(), 1u);
}

TEST(ExpressionBitLength, LogicalAndOrProduceOneBit) {
  SimFixture f;
  MakeVar(f, "la", 16, 1);
  MakeVar(f, "lb", 8, 1);

  auto* and_expr = MakeBinary(f.arena, TokenKind::kAmpAmp,
                              MakeId(f.arena, "la"), MakeId(f.arena, "lb"));
  auto r1 = EvalExpr(and_expr, f.ctx, f.arena);
  EXPECT_EQ(r1.width, 1u);

  auto* or_expr = MakeBinary(f.arena, TokenKind::kPipePipe,
                             MakeId(f.arena, "la"), MakeId(f.arena, "lb"));
  auto r2 = EvalExpr(or_expr, f.ctx, f.arena);
  EXPECT_EQ(r2.width, 1u);
}

TEST(ExpressionBitLength, ImplicationAndEquivalenceProduceOneBit) {
  SimFixture f;
  MakeVar(f, "ia", 16, 1);
  MakeVar(f, "ib", 8, 0);

  auto* impl = MakeBinary(f.arena, TokenKind::kArrow, MakeId(f.arena, "ia"),
                          MakeId(f.arena, "ib"));
  auto r1 = EvalExpr(impl, f.ctx, f.arena);
  EXPECT_EQ(r1.width, 1u);
  EXPECT_EQ(r1.ToUint64(), 0u);

  auto* equiv = MakeBinary(f.arena, TokenKind::kLtDashGt, MakeId(f.arena, "ia"),
                           MakeId(f.arena, "ib"));
  auto r2 = EvalExpr(equiv, f.ctx, f.arena);
  EXPECT_EQ(r2.width, 1u);
  EXPECT_EQ(r2.ToUint64(), 0u);
}

TEST(ExpressionBitLength, ComparisonOpsProduceOneBit) {
  SimFixture f;
  MakeVar(f, "ca", 16, 5);
  MakeVar(f, "cb", 8, 5);

  for (TokenKind op : {TokenKind::kEqEq, TokenKind::kBangEq, TokenKind::kEqEqEq,
                       TokenKind::kBangEqEq, TokenKind::kLt, TokenKind::kGt,
                       TokenKind::kLtEq, TokenKind::kGtEq}) {
    auto* expr =
        MakeBinary(f.arena, op, MakeId(f.arena, "ca"), MakeId(f.arena, "cb"));
    auto result = EvalExpr(expr, f.ctx, f.arena);
    EXPECT_EQ(result.width, 1u);
  }
}

TEST(ExpressionBitLength, ShiftAmountIsSelfDetermined) {
  SimFixture f;
  MakeVar(f, "sd", 4, 0x8);
  MakeVar(f, "sa", 32, 1);
  auto* expr = MakeBinary(f.arena, TokenKind::kGtGt, MakeId(f.arena, "sd"),
                          MakeId(f.arena, "sa"));
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 4u);
  EXPECT_EQ(result.ToUint64(), 4u);
}

TEST(ExpressionBitLength, TernaryConditionIsSelfDetermined) {
  SimFixture f;
  MakeVar(f, "tc32", 32, 1);
  MakeVar(f, "ttv", 4, 0xA);
  MakeVar(f, "tfv", 4, 0x5);

  auto* tern = f.arena.Create<Expr>();
  tern->kind = ExprKind::kTernary;
  tern->condition = MakeId(f.arena, "tc32");
  tern->true_expr = MakeId(f.arena, "ttv");
  tern->false_expr = MakeId(f.arena, "tfv");
  auto result = EvalExpr(tern, f.ctx, f.arena);
  EXPECT_EQ(result.width, 4u);
}

TEST(ExpressionBitLength, ReplicationWidthIsCountTimesElement) {
  SimFixture f;
  MakeVar(f, "re", 8, 0xFF);
  auto* repl = f.arena.Create<Expr>();
  repl->kind = ExprKind::kReplicate;
  repl->repeat_count = MakeInt(f.arena, 3);
  repl->elements.push_back(MakeId(f.arena, "re"));
  auto result = EvalExpr(repl, f.ctx, f.arena);
  EXPECT_EQ(result.width, 24u);
}

TEST(ExpressionBitLength, UnsizedConstantLiteralYieldsAtLeast32Bits) {
  SimFixture f;
  auto* lit = MakeInt(f.arena, 42);
  auto result = EvalExpr(lit, f.ctx, f.arena);
  EXPECT_GE(result.width, 32u);
}

TEST(ExpressionBitLength, SizedConstantLiteralYieldsGivenWidth) {
  SimFixture f;
  auto* lit = f.arena.Create<Expr>();
  lit->kind = ExprKind::kIntegerLiteral;
  lit->text = "8'hFF";
  lit->int_val = 0xFF;
  auto result = EvalExpr(lit, f.ctx, f.arena);
  EXPECT_EQ(result.width, 8u);
}

TEST(ExpressionBitLength, ArithmeticResultUsesMaxOperandWidth) {
  SimFixture f;
  MakeVar(f, "aw8", 8, 0xFF);
  MakeVar(f, "bw16", 16, 0x0001);
  for (TokenKind op : {TokenKind::kPlus, TokenKind::kMinus, TokenKind::kStar,
                       TokenKind::kSlash, TokenKind::kPercent, TokenKind::kAmp,
                       TokenKind::kPipe, TokenKind::kCaret,
                       TokenKind::kCaretTilde, TokenKind::kTildeCaret}) {
    auto* expr = MakeBinary(f.arena, op, MakeId(f.arena, "aw8"),
                            MakeId(f.arena, "bw16"));
    auto result = EvalExpr(expr, f.ctx, f.arena);
    EXPECT_EQ(result.width, 16u);
  }
}

TEST(ExpressionBitLength, UnaryPlusMinusTildePreserveOperandWidth) {
  SimFixture f;
  MakeVar(f, "uw", 12, 0x123);
  for (TokenKind op :
       {TokenKind::kPlus, TokenKind::kMinus, TokenKind::kTilde}) {
    auto* expr = MakeUnary(f.arena, op, MakeId(f.arena, "uw"));
    auto result = EvalExpr(expr, f.ctx, f.arena);
    EXPECT_EQ(result.width, 12u);
  }
}

TEST(ExpressionBitLength, ConcatenationResultIsSumOfOperandWidths) {
  SimFixture f;
  MakeVar(f, "cca", 8, 0xAA);
  MakeVar(f, "ccb", 16, 0xBBCC);
  auto* concat = f.arena.Create<Expr>();
  concat->kind = ExprKind::kConcatenation;
  concat->elements = {MakeId(f.arena, "cca"), MakeId(f.arena, "ccb")};
  auto result = EvalExpr(concat, f.ctx, f.arena);
  EXPECT_EQ(result.width, 24u);
}

TEST(ExpressionBitLength, LogicalAndOperandIsSelfDetermined) {
  SimFixture f;
  MakeVar(f, "laa", 16, 0xFFFF);
  MakeVar(f, "lab", 16, 0x0001);
  auto* add = MakeBinary(f.arena, TokenKind::kPlus, MakeId(f.arena, "laa"),
                         MakeId(f.arena, "lab"));
  auto* one = MakeInt(f.arena, 1);
  auto* land = MakeBinary(f.arena, TokenKind::kAmpAmp, add, one);
  auto result = EvalExpr(land, f.ctx, f.arena, 64);
  EXPECT_EQ(result.width, 1u);
  EXPECT_EQ(result.ToUint64(), 0u);
}

TEST(ExpressionBitLength, ReductionXorOperandIsSelfDetermined) {
  SimFixture f;
  MakeVar(f, "rxa", 16, 0xFFFF);
  MakeVar(f, "rxb", 16, 0x0001);
  auto* add = MakeBinary(f.arena, TokenKind::kPlus, MakeId(f.arena, "rxa"),
                         MakeId(f.arena, "rxb"));
  auto* xor_reduce = MakeUnary(f.arena, TokenKind::kCaret, add);
  auto result = EvalExpr(xor_reduce, f.ctx, f.arena, 64);
  EXPECT_EQ(result.width, 1u);
  EXPECT_EQ(result.ToUint64(), 0u);
}

TEST(ExpressionBitLength, ConcatenationOperandIsSelfDetermined) {
  SimFixture f;
  MakeVar(f, "csa", 16, 0xFFFF);
  MakeVar(f, "csb", 16, 0x0001);
  auto* add = MakeBinary(f.arena, TokenKind::kPlus, MakeId(f.arena, "csa"),
                         MakeId(f.arena, "csb"));
  auto* one_bit = f.arena.Create<Expr>();
  one_bit->kind = ExprKind::kIntegerLiteral;
  one_bit->text = "1'b1";
  one_bit->int_val = 1;
  auto* concat = f.arena.Create<Expr>();
  concat->kind = ExprKind::kConcatenation;
  concat->elements = {add, one_bit};
  auto result = EvalExpr(concat, f.ctx, f.arena, 64);
  EXPECT_EQ(result.width, 17u);
  EXPECT_EQ(result.ToUint64(), 1u);
}

TEST(ExpressionBitLength, ReplicationElementIsSelfDetermined) {
  SimFixture f;
  MakeVar(f, "rea", 16, 0xFFFF);
  MakeVar(f, "reb", 16, 0x0001);
  auto* add = MakeBinary(f.arena, TokenKind::kPlus, MakeId(f.arena, "rea"),
                         MakeId(f.arena, "reb"));
  auto* repl = f.arena.Create<Expr>();
  repl->kind = ExprKind::kReplicate;
  repl->repeat_count = MakeInt(f.arena, 2);
  repl->elements.push_back(add);
  auto result = EvalExpr(repl, f.ctx, f.arena, 64);
  EXPECT_EQ(result.width, 32u);
  EXPECT_EQ(result.ToUint64(), 0u);
}

TEST(ExpressionBitLength, ShiftResultTakesLeftOperandWidthEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  logic [7:0] a;\n"
                      "  logic [7:0] r;\n"
                      "  initial begin\n"
                      "    a = 8'hFF;\n"
                      "    r = a << 4;\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            0xF0u);
}

TEST(ExpressionBitLength, TernaryResultWidthIsMaxOfBranchesEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  logic [7:0] wide;\n"
                      "  logic [3:0] narrow;\n"
                      "  logic [7:0] r;\n"
                      "  initial begin\n"
                      "    wide = 8'hC3;\n"
                      "    narrow = 4'h5;\n"
                      "    r = 1'b1 ? wide : narrow;\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            0xC3u);
}

TEST(ExpressionBitLength, ConcatenationSumWidthDeterminesLayoutEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  logic [11:0] r;\n"
                      "  initial r = {4'hA, 8'hBC};\n"
                      "endmodule\n",
                      "r"),
            0xABCu);
}

TEST(ExpressionBitLength, ReplicationCountTimesInnerWidthEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  logic [7:0] a;\n"
                      "  logic [11:0] r;\n"
                      "  initial begin\n"
                      "    a = 8'hFF;\n"
                      "    r = {3{a[3:0]}};\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            0xFFFu);
}

TEST(ExpressionBitLength, ConcatenationSumWidthOverNetOperandsEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  wire [7:0] a = 8'hAA;\n"
                      "  wire [7:0] b = 8'hBB;\n"
                      "  wire [15:0] r;\n"
                      "  assign r = {a, b};\n"
                      "endmodule\n",
                      "r"),
            0xAABBu);
}

TEST(ExpressionBitLength, ConcatenationSumWidthWithParameterOperandEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  parameter [7:0] P = 8'hC3;\n"
                      "  logic [3:0] a;\n"
                      "  logic [11:0] r;\n"
                      "  initial begin\n"
                      "    a = 4'h5;\n"
                      "    r = {P, a};\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            0xC35u);
}

TEST(ExpressionBitLength, ConcatenationSumWidthInDeclInitializerEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  logic [11:0] r = {4'hA, 8'hBC};\n"
                      "endmodule\n",
                      "r"),
            0xABCu);
}

TEST(ExpressionBitLength, ReplicationCountFromParameterEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  parameter N = 3;\n"
                      "  logic [3:0] a;\n"
                      "  logic [11:0] r;\n"
                      "  initial begin\n"
                      "    a = 4'hA;\n"
                      "    r = {N{a}};\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            0xAAAu);
}

TEST(ExpressionBitLength, ReplicationCountFromLocalparamEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  localparam M = 3;\n"
                      "  logic [3:0] a;\n"
                      "  logic [11:0] r;\n"
                      "  initial begin\n"
                      "    a = 4'hA;\n"
                      "    r = {M{a}};\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            0xAAAu);
}

TEST(ExpressionBitLength, ArithmeticMaxWidthOverDifferingOperandsEndToEnd) {
  EXPECT_EQ(RunAndGet("module m;\n"
                      "  logic [7:0] a;\n"
                      "  logic [3:0] b;\n"
                      "  logic [7:0] r;\n"
                      "  initial begin\n"
                      "    a = 8'h1F;\n"
                      "    b = 4'h1;\n"
                      "    r = a + b;\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            0x20u);
}

TEST(ExpressionBitLengthSim, ComparisonSizesBothOperandsToTheWider) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  bit [1:0] a = 3, b = 3, c = 0, d = 0;\n"
      "  logic signed [3:0] s = -1;\n"
      "  initial $display(\"%0d %0d %0d %0d\", a + b + c + d != 6,\n"
      "                   a + b + c + d == 6, a + b > 5, s == -1);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0 1 1 1\n");
}

TEST(ExpressionBitLengthSim,
     EveryOperatorOfTheTableTakesItsWidthInAWiderContext) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  logic [3:0] a = 4'hF, b = 4'h1, z4 = 0;\n"
          "  logic [5:0] b6 = 6'h3;\n"
          "  logic [7:0] r;\n"
          "  initial begin\n"
          "    r = a + b; $write(\"%h \", r); r = z4 - b; $write(\"%h \", r);\n"
          "    r = a * a; $write(\"%h \", r); r = {4'h0, a} / b; $write(\"%h "
          "\", r);\n"
          "    r = ~a; $write(\"%h \", r); r = -b; $write(\"%h \", r);\n"
          "    r = +a; $write(\"%h \", r); r = a & ~b; $write(\"%h \", r);\n"
          "    r = a | ~b; $write(\"%h \", r); r = a ^ ~b; $write(\"%h \", "
          "r);\n"
          "    r = a ^~ b; $write(\"%h \", r); r = a ~^ b; $display(\"%h\", "
          "r);\n"
          "    r = a << 1; $write(\"%h \", r); r = a <<< 1; $write(\"%h \", "
          "r);\n"
          "    r = (a << 1) >> 1; $write(\"%h \", r);\n"
          "    r = (a <<< 1) >>> 1; $write(\"%h \", r);\n"
          "    r = a ** 2; $write(\"%h \", r); r = 2'd3 ** b6; $write(\"%h \", "
          "r);\n"
          "    r = a << b6; $display(\"%h\", r);\n"
          "    r = (a + b) == 5'h10; $write(\"%h \", r);\n"
          "    r = ~(a == b); $write(\"%h \", r); r = ~(a && b); $write(\"%h "
          "\", r);\n"
          "    r = ~(a || b); $write(\"%h \", r); r = ~(a -> b); $write(\"%h "
          "\", r);\n"
          "    r = ~(a <-> b); $write(\"%h \", r); r = ~&a; $write(\"%h \", "
          "r);\n"
          "    r = ~(&a); $write(\"%h \", r); r = ~(|a); $write(\"%h \", r);\n"
          "    r = ~(^a); $write(\"%h \", r); r = ~(!a); $display(\"%h\", r);\n"
          "    r = (a + b) > 4'h0; $write(\"%h \", r);\n"
          "    r = 1 ? a + b : 0; $write(\"%h \", r);\n"
          "    r = {a + b}; $write(\"%h \", r); r = {2{a + b}}; $write(\"%h "
          "\", r);\n"
          "    r = (a + b) && 1; $write(\"%h \", r); r = |(a + b); $write(\"%h "
          "\", r);\n"
          "    r = (a + b) % 5'h11; $write(\"%h \", r);\n"
          "    r = (a + b) % 4'h3; $display(\"%h\", r);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\",\n"
          "             $bits(a + b6), $bits(a == b6), $bits(a && b6), "
          "$bits(&b6),\n"
          "             $bits(a << b6), $bits(1 ? a : b6), $bits({a, b6}),\n"
          "             $bits({3{a, b6}}), $bits(5), $bits(3'd5), $bits(-a));\n"
          "  end\n"
          "endmodule\n",
          f),
      "10 ff e1 0f f0 ff 0f 0e ff f1 f1 f1\n"
      "1e 1e 0f 0f e1 1b 78\n"
      "01 ff fe fe fe fe 00 fe fe ff ff\n"
      "00 10 00 00 00 00 10 01\n"
      "6 1 1 1 4 6 10 30 32 3 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExpressionBitLengthSim,
     DISABLED_AGenerateBlocksNetSizesItsContinuousAssignment) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  wire [3:0] a = 4'hF, b = 4'h1;\n"
                       "  wire [3:0] w4;\n"
                       "  wire [7:0] w8;\n"
                       "  logic [3:0] p = 4'h5, q = 4'hA;\n"
                       "  if (1) begin : gi\n"
                       "    wire [7:0] w; assign w = a + b;\n"
                       "    wire [7:0] w4; assign w4 = a + b;\n"
                       "    wire [3:0] w8; assign w8 = a + b;\n"
                       "    wire [11:0] s; assign s = {>> {p, q}};\n"
                       "  end\n"
                       "  case (1) 1: begin : gc wire [7:0] w; assign w = a + "
                       "b; end endcase\n"
                       "  for (genvar k = 0; k < 1; k++) begin : gf\n"
                       "    wire [7:0] w; assign w = a + b;\n"
                       "  end\n"
                       "  initial #1 $display(\"%h %h %h %h %h %h\", gi.w, "
                       "gi.w4, gi.w8, gc.w,\n"
                       "                      gf[0].w, gi.s);\n"
                       "endmodule\n",
                       f),
            "10 10 0 10 10 5a0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ExpressionBitLength, UnsizedOperandsWidenToASixtyFourBitLhs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [63:0] r;\n"
      "  initial r = 'hFFFF_FFFF + 1;\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x100000000u);
}

struct WideTarget {
  std::string_view before;
  std::string_view declarations;
  std::string_view target;
};

constexpr WideTarget kWideTargets[] = {
    {"", "class C; longint unsigned a [2]; endclass C c = new;", "c.a[1]"},
    {"", "class C; static longint unsigned a [2]; endclass C c = new;",
     "c.a[1]"},
    {"",
     "typedef longint unsigned pair_t [2];\n"
     "  class C; pair_t a; endclass C c = new;",
     "c.a[1]"},
    {"", "class C; bit [1:0][63:0] v; endclass C c = new;", "c.v[1]"},
    {"", "class C; bit [99:0] w; endclass C c = new;", "c.w[80:20]"},
    {"", "class C; bit [99:0] w; endclass C c = new;", "c.w[20+:40]"},
    {"", "class C; bit [99:0] w; endclass C c = new;", "c.w[80-:61]"},
    {"", "struct { longint unsigned a [2]; } s;", "s.a[1]"},
    {"module n; longint unsigned a [2]; endmodule\n", "n u();", "u.a[1]"},
    {"", "bit [3:0][15:0] v;", "v[2:0]"},
    {"", "longint unsigned g [2][2];", "g[1][0]"},
    {"", "bit [99:0] e [2];", "e[1][80:20]"},
    {"", "bit [1:0][63:0] e [2];", "e[1][0]"},
    {"module n; bit [99:0] w [2]; endmodule\n", "n u();", "u.w[1][80:20]"},
    {"module n; longint unsigned g [2][2]; endmodule\n", "n u();", "u.g[1][0]"},
    {"module n; bit [1:0][63:0] e [2]; endmodule\n", "n u();", "u.e[1][1]"},
    {"package p; bit [99:0] w [2]; endpackage\n", "", "p::w[1][80:20]"},
    {"package p; longint unsigned g [2][2]; endpackage\n", "", "p::g[1][0]"},
};

constexpr WideTarget kWideTargetsOfABlockingAssignment[] = {
    {"", "class C; longint unsigned a [] = new[2]; endclass C c = new;",
     "c.a[1]"},
    {"", "longint unsigned a [] = new[2];", "a[1]"},
    {"", "longint unsigned q [$] = {0, 0};", "q[1]"},
    {"", "bit [99:0] q [$] = {0, 0};", "q[1][80:20]"},
    {"", "longint unsigned aa [string];", "aa[\"k\"]"},
    {"", "bit [99:0] aa [int] = '{3: 0};", "aa[3][80:20]"},
    {"", "struct { longint unsigned a []; } s = '{a: '{0, 0}};", "s.a[1]"},
    {"", "struct { longint unsigned a [int]; } s;", "s.a[1]"},
    {"",
     "typedef struct { longint unsigned a [2]; } st;\n"
     "  class C; st s; endclass C c = new;",
     "c.s.a[1]"},
};

void ExpectTheCarryKept(const WideTarget& place, std::string_view assign) {
  std::string src(place.before);
  src.append("module m;\n  int unsigned x = 32'hFFFF_FFFF, y = 1;\n  ")
      .append(place.declarations)
      .append("\n  initial begin\n    #1 ")
      .append(place.target)
      .append(assign)
      .append("x + y;\n    #1 $display(\"%0d\", ")
      .append(place.target)
      .append(");\n  end\nendmodule\n");
  SCOPED_TRACE(src);
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), "4294967296\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectedTargetWidth, KeepsTheCarryOfABlockingAssignment) {
  for (const WideTarget& place : kWideTargets) ExpectTheCarryKept(place, " = ");
  for (const WideTarget& place : kWideTargetsOfABlockingAssignment)
    ExpectTheCarryKept(place, " = ");
}

TEST(SelectedTargetWidth, KeepsTheCarryOfANonblockingAssignment) {
  for (const WideTarget& place : kWideTargets)
    ExpectTheCarryKept(place, " <= ");
}

TEST(SelectedTargetWidth, KeepsTheCarryInAMethod) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  int unsigned x = 32'hFFFF_FFFF, y = 1;\n"
                 "  class B; longint unsigned b [2]; endclass\n"
                 "  class C extends B;\n"
                 "    longint unsigned a [2];\n"
                 "    static longint unsigned s [2];\n"
                 "    bit [99:0] w;\n"
                 "    function void put();\n"
                 "      a[0] = x + y; this.a[1] = x + y;\n"
                 "      super.b[1] = x + y; s[1] = x + y;\n"
                 "      w[80:20] = x + y;\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  C c = new;\n"
                 "  initial begin\n"
                 "    c.put();\n"
                 "    $display(\"%0d %0d %0d\", c.a[0], c.a[1], c.b[1]);\n"
                 "    $display(\"%0d %0d\", c.s[1], c.w[80:20]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "4294967296 4294967296 4294967296\n4294967296 4294967296\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectedTargetWidth, KeepsTheCarryInAnArrayFormal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  int unsigned x = 32'hFFFF_FFFF, y = 1;\n"
                 "  longint unsigned a [2], b [2];\n"
                 "  task automatic put(output longint unsigned o [2]);\n"
                 "    o[0] = 0; o[1] = x + y;\n"
                 "  endtask\n"
                 "  function automatic void set(ref longint unsigned r [2]);\n"
                 "    r[1] = x + y;\n"
                 "  endfunction\n"
                 "  initial begin\n"
                 "    put(a); set(b); $display(\"%0d %0d\", a[1], b[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "4294967296 4294967296\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectedTargetWidth, LeavesANarrowerTargetTheWidthOfTheOperands) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  bit [3:0] p = 15, q = 1;\n"
                       "  bit [7:0] u = 8'hC0, w = 8'hC4;\n"
                       "  bit [7:0] v = 0;\n"
                       "  bit [7:0] e [2] = '{0, 0};\n"
                       "  string s = \"xy\";\n"
                       "  string t [2] = '{\"xy\", \"xy\"};\n"
                       "  class C; bit [7:0] v; string s = \"xy\"; endclass\n"
                       "  C c = new;\n"
                       "  initial begin\n"
                       "    v[3] = (p + q) >> 4; v[1:0] = (p + q) >> 4;\n"
                       "    e[1][5] = (p + q) >> 4; c.v[3] = (p + q) >> 4;\n"
                       "    $display(\"%b %b %b\", v, e[1], c.v);\n"
                       "    s[0] = (u + w) >> 1; t[1][0] = (u + w) >> 1;\n"
                       "    c.s[0] = (u + w) >> 1;\n"
                       "    $display(\"%s %s %s\", s, t[1], c.s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "00000000 00000000 00000000\nBy By By\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectedTargetWidth, ConvertsARealForARealElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  class C; real r [2]; endclass\n"
                       "  struct { real r [2]; } s;\n"
                       "  C c = new;\n"
                       "  initial begin\n"
                       "    c.r[1] = 3 / 2.0; s.r[1] = 7 / 2;\n"
                       "    $display(\"%0.1f %0.1f\", c.r[1], s.r[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1.5 3.0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SelectedTargetWidth, CallsAnIndexFunctionOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  int calls = 0;\n"
                       "  logic [7:0] mem [4];\n"
                       "  function int next(); calls++; return calls; "
                       "endfunction\n"
                       "  initial begin\n"
                       "    mem[next()] = 8'hA5; $write(\"%0d \", calls);\n"
                       "    mem[next()][3:0] = 4'hC; $write(\"%0d \", calls);\n"
                       "    $display(\"%h %h %h\", mem[1], mem[2], mem[3]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2 a5 xc xx\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
