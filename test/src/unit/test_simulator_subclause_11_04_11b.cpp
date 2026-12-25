#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>

#include "builders_ast.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_array_method_places.h"
#include "helpers_eval_op.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(TernaryOperatorSim, TernaryMultipleInExpression) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a, b, result;\n"
      "  initial begin\n"
      "    a = 1;\n"
      "    b = 0;\n"
      "    result = (a ? 10 : 20) + (b ? 30 : 40);\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 50u);
}

TEST(TernaryOperatorSim, TernaryResultInComputation) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int sel, result;\n"
      "  initial begin\n"
      "    sel = 1;\n"
      "    result = (sel ? 6 : 3) * 7;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(TernaryOperatorSim, TernaryBitSelectCondition) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] flags;\n"
      "  int result;\n"
      "  initial begin\n"
      "    flags = 8'b0000_0100;\n"
      "    result = flags[2] ? 1 : 0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(TernaryOperatorSim, TernaryPartSelectOperands) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] data;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    data = 16'hABCD;\n"
      "    result = 1 ? data[15:8] : data[7:0];\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0xABu);
}

TEST(TernaryOperatorSim, TernaryResultWidth8Bit) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b, result;\n"
      "  initial begin\n"
      "    a = 8'hFF;\n"
      "    b = 8'h01;\n"
      "    result = 1 ? a : b;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 8u);
  EXPECT_EQ(var->value.ToUint64(), 0xFFu);
}

TEST(TernaryOperatorSim, TernaryResultWidth32Bit) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    result = 1 ? 32'hDEAD_BEEF : 32'h0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.width, 32u);
  EXPECT_EQ(var->value.ToUint64(), 0xDEADBEEFu);
}

TEST(TernaryOperatorSim, TernaryNestedOuterFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    result = 0 ? (1 ? 10 : 20) : 30;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 30u);
}

TEST(TernaryOperatorSim, TernaryChainedDefault) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int sel, result;\n"
      "  initial begin\n"
      "    sel = 5;\n"
      "    result = (sel == 0) ? 100 :\n"
      "             (sel == 1) ? 200 :\n"
      "             (sel == 2) ? 300 : 999;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 999u);
}

TEST(TernaryOperatorSim, TernaryLogicalAndCondition) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a, b, result;\n"
      "  initial begin\n"
      "    a = 3;\n"
      "    b = 4;\n"
      "    result = (a && b) ? 55 : 66;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 55u);
}

TEST(ConditionalAmbiguousCondition, BothBranchSideEffectsExecute) {
  SimFixture f;
  MakeVar4(f, "cond", 1, 0, 1);
  MakeVar(f, "se_t", 8, 99);
  MakeVar(f, "se_f", 8, 99);
  EvalExpr(MakeTernary(f.arena, MakeId(f.arena, "cond"),
                       MakeAssignExpr(f.arena, "se_t", 11),
                       MakeAssignExpr(f.arena, "se_f", 22)),
           f.ctx, f.arena);
  EXPECT_EQ(f.ctx.FindVariable("se_t")->value.ToUint64(), 11u);
  EXPECT_EQ(f.ctx.FindVariable("se_f")->value.ToUint64(), 22u);
}

TEST(ConditionalAmbiguousCondition, AllZeroBranchesCombineToZero) {
  SimFixture f;
  MakeVar4(f, "xc", 1, 0, 1);
  MakeVar(f, "t", 4, 0b0000);
  MakeVar(f, "e", 4, 0b0000);
  auto result =
      EvalExpr(MakeTernary(f.arena, MakeId(f.arena, "xc"), MakeId(f.arena, "t"),
                           MakeId(f.arena, "e")),
               f.ctx, f.arena);
  EXPECT_EQ(result.words[0].aval, 0u);
  EXPECT_EQ(result.words[0].bval, 0u);
}

TEST(ConditionalAmbiguousCondition, AllOneBranchesCombineToOne) {
  SimFixture f;
  MakeVar4(f, "xc", 1, 0, 1);
  MakeVar(f, "t", 4, 0b1111);
  MakeVar(f, "e", 4, 0b1111);
  auto result =
      EvalExpr(MakeTernary(f.arena, MakeId(f.arena, "xc"), MakeId(f.arena, "t"),
                           MakeId(f.arena, "e")),
               f.ctx, f.arena);
  EXPECT_EQ(result.words[0].aval, 0b1111u);
  EXPECT_EQ(result.words[0].bval, 0u);
}

TEST(ConditionalAmbiguousCondition, AllDifferingBitsBecomeX) {
  SimFixture f;
  MakeVar4(f, "xc", 1, 0, 1);
  MakeVar(f, "t", 4, 0b1010);
  MakeVar(f, "e", 4, 0b0101);
  auto result =
      EvalExpr(MakeTernary(f.arena, MakeId(f.arena, "xc"), MakeId(f.arena, "t"),
                           MakeId(f.arena, "e")),
               f.ctx, f.arena);
  EXPECT_EQ(result.words[0].aval & ~result.words[0].bval, 0u);
  EXPECT_EQ(result.words[0].bval, 0b1111u);
}

TEST(ConditionalAmbiguousCondition, XInBranchesPropagates) {
  SimFixture f;
  MakeVar4(f, "xc", 1, 0, 1);
  auto* tv = f.ctx.CreateVariable("t", 4);
  tv->value = MakeLogic4Vec(f.arena, 4);
  tv->value.words[0].aval = 0b1111;
  tv->value.words[0].bval = 0b0010;
  MakeVar(f, "e", 4, 0b1111);
  auto result =
      EvalExpr(MakeTernary(f.arena, MakeId(f.arena, "xc"), MakeId(f.arena, "t"),
                           MakeId(f.arena, "e")),
               f.ctx, f.arena);

  EXPECT_NE(result.words[0].bval & 0b0010u, 0u);
}

TEST(ConditionalAmbiguousCondition, DifferentWidthBranchesCombinedToMaxWidth) {
  SimFixture f;
  MakeVar4(f, "xc", 1, 0, 1);
  MakeVar(f, "narrow", 4, 0b1111);
  MakeVar(f, "wide", 8, 0b11110000);
  auto result =
      EvalExpr(MakeTernary(f.arena, MakeId(f.arena, "xc"),
                           MakeId(f.arena, "narrow"), MakeId(f.arena, "wide")),
               f.ctx, f.arena);
  EXPECT_EQ(result.width, 8u);
}

TEST(ConditionalAmbiguousCondition, MultiBitPartialXTriggersAmbiguous) {
  SimFixture f;
  auto* cv = f.ctx.CreateVariable("cond", 4);
  cv->value = MakeLogic4Vec(f.arena, 4);
  cv->value.words[0].aval = 0b0000;
  cv->value.words[0].bval = 0b0010;
  MakeVar(f, "t", 4, 0b1100);
  MakeVar(f, "e", 4, 0b1010);
  auto result =
      EvalExpr(MakeTernary(f.arena, MakeId(f.arena, "cond"),
                           MakeId(f.arena, "t"), MakeId(f.arena, "e")),
               f.ctx, f.arena);

  EXPECT_EQ(result.words[0].aval, 0b1110u);
  EXPECT_EQ(result.words[0].bval, 0b0110u);
}

TEST(TernaryOperatorSim, CondPredicateTripleAndBothTrue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a, b, result;\n"
      "  initial begin\n"
      "    a = 1;\n"
      "    b = 1;\n"
      "    result = a &&& b ? 42 : 99;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(TernaryOperatorSim, CondPredicateTripleAndFirstFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a, b, result;\n"
      "  initial begin\n"
      "    a = 0;\n"
      "    b = 1;\n"
      "    result = a &&& b ? 42 : 99;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(TernaryOperatorSim, CondPredicateTripleAndSecondFalse) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a, b, result;\n"
      "  initial begin\n"
      "    a = 1;\n"
      "    b = 0;\n"
      "    result = a &&& b ? 42 : 99;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(ConditionalRealResult, IntegralSelectedBranchCastToReal) {
  double v = RunAndGetReal(
      "module t;\n"
      "  real r;\n"
      "  initial r = 1 ? 5 : 2.5;\n"
      "endmodule\n",
      "r");
  EXPECT_DOUBLE_EQ(v, 5.0);
}

TEST(ConditionalRealResult, IntegralUnselectedBranchStillForcesReal) {
  double v = RunAndGetReal(
      "module t;\n"
      "  real r;\n"
      "  initial r = 0 ? 2.5 : 7;\n"
      "endmodule\n",
      "r");
  EXPECT_DOUBLE_EQ(v, 7.0);
}

TEST(ConditionalRealResult, SignedIntegralBranchCastPreservesSign) {
  double v = RunAndGetReal(
      "module t;\n"
      "  int i;\n"
      "  real r;\n"
      "  initial begin\n"
      "    i = -3;\n"
      "    r = 1 ? i : 2.5;\n"
      "  end\n"
      "endmodule\n",
      "r");
  EXPECT_DOUBLE_EQ(v, -3.0);
}

TEST(ConditionalRealResult, BothBranchesRealUnchanged) {
  double v = RunAndGetReal(
      "module t;\n"
      "  real r;\n"
      "  initial r = 1 ? 2.5 : 3.5;\n"
      "endmodule\n",
      "r");
  EXPECT_DOUBLE_EQ(v, 2.5);
}

TEST(ConditionalAmbiguousCondition,
     XConditionEqualBranchesReturnsValueEndToEnd) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic c;\n"
                      "  logic [3:0] a, b, r;\n"
                      "  initial begin\n"
                      "    c = 1'bx;\n"
                      "    a = 4'hA;\n"
                      "    b = 4'hA;\n"
                      "    r = c ? a : b;\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            0xAu);
}

TEST(ConditionalAmbiguousCondition, XConditionDiffersCombinesBitwiseEndToEnd) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic c;\n"
      "  logic [3:0] a, b, r;\n"
      "  logic bit3, bit1;\n"
      "  integer unk;\n"
      "  initial begin\n"
      "    c = 1'bx;\n"
      "    a = 4'b1100;\n"
      "    b = 4'b1000;\n"
      "    r = c ? a : b;\n"
      "    unk = $isunknown(r);\n"
      "    bit3 = r[3];\n"
      "    bit1 = r[1];\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"unk", 1u}, {"bit3", 1u}, {"bit1", 0u}});
}

TEST(ConditionalAmbiguousCondition,
     ZConditionEqualBranchesReturnsValueEndToEnd) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic c;\n"
                      "  logic [3:0] a, b, r;\n"
                      "  initial begin\n"
                      "    c = 1'bz;\n"
                      "    a = 4'hA;\n"
                      "    b = 4'hA;\n"
                      "    r = c ? a : b;\n"
                      "  end\n"
                      "endmodule\n",
                      "r"),
            0xAu);
}

TEST(TernaryOperatorSim, PackedStructAggregateBranchSelected) {
  EXPECT_EQ(
      RunAndGet("module t;\n"
                "  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } "
                "pair_t;\n"
                "  pair_t s1, s2, r;\n"
                "  initial begin\n"
                "    s1 = '{4'hA, 4'h5};\n"
                "    s2 = '{4'h3, 4'hC};\n"
                "    r = 1 ? s1 : s2;\n"
                "  end\n"
                "endmodule\n",
                "r"),
      0xA5u);
}

TEST(ConditionalRealResult, AmbiguousRealBranchesNotEquivalentReturnDefault) {
  double v = RunAndGetReal(
      "module t;\n"
      "  logic c;\n"
      "  real r;\n"
      "  initial begin\n"
      "    c = 1'bx;\n"
      "    r = c ? 2.5 : 3.5;\n"
      "  end\n"
      "endmodule\n",
      "r");
  EXPECT_DOUBLE_EQ(v, 0.0);
}

TEST(ConditionalRealResult, AmbiguousRealBranchesEquivalentReturnValue) {
  double v = RunAndGetReal(
      "module t;\n"
      "  logic c;\n"
      "  real r;\n"
      "  initial begin\n"
      "    c = 1'bx;\n"
      "    r = c ? 4.5 : 4.5;\n"
      "  end\n"
      "endmodule\n",
      "r");
  EXPECT_DOUBLE_EQ(v, 4.5);
}

TEST(ConditionalOperatorSim, UnpackedArrayOperandsYieldTheChosenArray) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int a[2] = '{1, 2}, b[2] = '{9, 8}, c[2] = '{1, 3}, r[2];\n"
      "  logic [3:0] la[2] = '{4'd1, 4'd2}, lb[2] = '{4'd1, 4'd3}, lr[2];\n"
      "  logic x = 1'bx;\n"
      "  initial begin\n"
      "    r = 1 ? a : b; $write(\"%0d %0d \", r[0], r[1]);\n"
      "    r = 0 ? a : b; $write(\"%0d %0d \", r[0], r[1]);\n"
      "    r = x ? a : c; $write(\"%0d %0d \", r[0], r[1]);\n"
      "    lr = x ? la : lb; $display(\"%b %b\", lr[0], lr[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 2 9 8 1 0 0001 xxxx\n");
}

TEST(ConditionalOperatorSim, PredicateIsReadByItsTruthValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [127:0] c = 128'h1 << 100;\n"
                       "  real z = -0.0;\n"
                       "  logic [3:0] v = 4'b1x00;\n"
                       "  initial $display(\"%0d %0d %0d\", c ? 1 : 2,\n"
                       "                   z ? 1 : 2, v ? 1 : 2);\n"
                       "endmodule\n",
                       f),
            "1 2 1\n");
}

TEST(ConditionalOperatorSim, UnchosenBranchIsNotEvaluated) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int aa[int];\n"
                       "  int k = 5, r;\n"
                       "  real rr = 1.5;\n"
                       "  logic signed [3:0] s = -1;\n"
                       "  logic signed [7:0] w = 0;\n"
                       "  initial begin\n"
                       "    r = aa.exists(k) ? aa[k] : -1;\n"
                       "    $display(\"%0d %0.1f %h\", r, 1'b1 ? 2 : rr,\n"
                       "             1'b1 ? s : w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "-1 2.0 ff\n");
  EXPECT_EQ(WarningCount(f.diag), 0u);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(ConditionalOperatorSim, AmbiguousPredicateOverOperandsNotLogicallyEqual) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C; endclass\n"
                 "module t;\n"
                 "  typedef struct { int i; logic [3:0] l; } s_t;\n"
                 "  logic s = 1'bx;\n"
                 "  logic [1:0] a = 2'bz0, r;\n"
                 "  C ca = new, cb = new, cr;\n"
                 "  string s1 = \"ab\", s2 = \"cd\", rs, re;\n"
                 "  s_t sa = '{5, 4'h3}, sb = '{5, 4'h4}, sr, se;\n"
                 "  initial begin\n"
                 "    r = s ? a : a;\n"
                 "    cr = s ? ca : cb;\n"
                 "    rs = s ? s1 : s2;\n"
                 "    re = s ? s1 : s1;\n"
                 "    sr = s ? sa : sb;\n"
                 "    se = s ? sa : sa;\n"
                 "    $display(\"%b %0d %0d %s %0d %b %0d\", r, cr == null,\n"
                 "             rs == \"\", re, sr.i, sr.l, se.i);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "x0 1 1 ab 0 xxxx 5\n");
}

TEST(ConditionalOperatorSim, RealBesideShortrealIsReal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  real r = 1.0000000001; shortreal sr = 2.5; bit s1 = 1, s0 = 0;\n"
          "  initial $display(\"%0d %0d %.10f %.10f\", $bits(s1 ? r : sr),\n"
          "                   $bits(s0 ? sr : r), s1 ? r : sr, s0 ? sr : r);\n"
          "endmodule\n",
          f),
      "64 64 1.0000000001 1.0000000001\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalOperatorSim,
     DISABLED_IntegralBesideShortrealIsCastToShortreal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  shortreal sr = 2.5; int i = 16777217; bit s1 = 1, s0 = 0;\n"
          "  initial $display(\"%0d %0d %.1f %.1f\", $bits(s1 ? sr : i),\n"
          "                   $bits(s1 ? i : sr), s0 ? sr : i, s1 ? i : sr);\n"
          "endmodule\n",
          f),
      "32 32 16777216.0 16777216.0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalOperatorSim,
     DISABLED_ClassBranchesTakeTheirCommonOrNonNullType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface class IC; endclass\n"
          "class A; function string nv(); return \"A\"; endfunction endclass\n"
          "class D extends A;\n"
          "  int d_only = 7;\n"
          "  function string nv(); return \"D\"; endfunction\n"
          "endclass\n"
          "class E extends A; function string nv(); return \"E\"; endfunction "
          "endclass\n"
          "module m;\n"
          "  bit s1 = 1, s0 = 0; D d; E e; A a;\n"
          "  initial begin\n"
          "    d = new; e = new; a = new;\n"
          "    $display(\"%s %s %s %s\", (s1 ? d : e).nv(), (s0 ? d : "
          "e).nv(),\n"
          "             (s1 ? d : a).nv(), (s0 ? a : d).nv());\n"
          "    $display(\"%s %0d\", (s1 ? null : d).nv(), (s0 ? null : "
          "d).d_only);\n"
          "  end\n"
          "endmodule\n",
          f),
      "A A A A\nD 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalOperatorSim, ClassBranchesYieldTheSelectedHandle) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface class IC; endclass\n"
          "class A; function string nv(); return \"A\"; endfunction endclass\n"
          "class D extends A;\n"
          "  int d_only = 7;\n"
          "  function string nv(); return \"D\"; endfunction\n"
          "endclass\n"
          "class E extends A; function string nv(); return \"E\"; endfunction "
          "endclass\n"
          "class C implements IC; endclass\n"
          "module m;\n"
          "  bit s1 = 1, s0 = 0; D d; E e; A a; IC ic; C c;\n"
          "  initial begin\n"
          "    d = new; e = new; a = new; c = new; ic = c;\n"
          "    $display(\"%b %b %b %b\", (s1 ? d : e) == d, (s0 ? d : e) == "
          "e,\n"
          "             (s1 ? a : d) == a, (s0 ? a : d) == d);\n"
          "    $display(\"%b %b %b\", (s1 ? ic : c) == c, (s1 ? null : d) == "
          "null,\n"
          "             (s1 ? null : null) == null);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 1 1\n1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalRealResult, AnAmbiguousIntegralBranchIsComparedAsReal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic c;\n"
                       "  real differ, same;\n"
                       "  initial begin\n"
                       "    differ = c ? 3 : 1.5;\n"
                       "    same = c ? 2 : 2.0;\n"
                       "    $display(\"%.1f %.1f\", differ, same);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0.0 2.0\n");
}

TEST(ConditionalRealResult, AnIntegralBranchIsEvaluatedOnItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit s = 1;\n"
                       "  int i = -3;\n"
                       "  int unsigned x = 32'hFFFF_FFFF, y = 1;\n"
                       "  logic [7:0] u = 0;\n"
                       "  logic [99:0] w = 100'h1_0000_0000_0000_0000;\n"
                       "  real a, b, c, d;\n"
                       "  initial begin\n"
                       "    a = (s ? i : 2.5) + u;\n"
                       "    b = s ? x + y : 2.5;\n"
                       "    c = !s ? 2.5 : x + y;\n"
                       "    d = s ? w : 2.5;\n"
                       "    $display(\"%.1f %.1f %.1f %.1f\", a, b, c, d);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "-3.0 0.0 0.0 18446744073709551616.0\n");
}

TEST(ConditionalAmbiguousCondition, AnUnsignedOperandMakesEveryBranchUnsigned) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic c;\n"
                       "  logic signed [3:0] a = -1;\n"
                       "  logic [7:0] b = 15, u = 0;\n"
                       "  struct packed { logic [7:0] m; } s = 15;\n"
                       "  int beside;\n"
                       "  initial begin\n"
                       "    beside = u + (c ? a : a);\n"
                       "    $display(\"%0d %0d %0d\", c ? a : b,\n"
                       "             c ? a : s.m[7:0], beside);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "15 15 15\n");
}

TEST(ConditionalAmbiguousCondition, SignedOperandsAreExtendedByTheirSign) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic c;\n"
                       "  logic signed [3:0] a = -1;\n"
                       "  logic signed [7:0] w = -1, v = -16;\n"
                       "  initial begin\n"
                       "    $display(\"%0d %b %b\", c ? a : w, c ? a : v,\n"
                       "             c ? v : a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "-1 1111xxxx 1111xxxx\n");
}

TEST(ConditionalAmbiguousCondition, PackedStructuresAreCombinedBitByBit) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct packed { logic [3:0] m; } s_t;\n"
                       "  logic c;\n"
                       "  s_t p = 4'b1100, q = 4'b1010;\n"
                       "  initial $display(\"%b\", c ? p : q);\n"
                       "endmodule\n",
                       f),
            "1xx0\n");
}

TEST(ConditionalOperatorSim, AnOperandWiderThanItsTargetKeepsItsHighBits) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [15:0] q[$] = '{16'hAB5C, 16'h1234};\n"
                       "  logic [3:0] n;\n"
                       "  bit c = 1;\n"
                       "  logic x = 1'bx;\n"
                       "  initial begin\n"
                       "    n = (c ? q[0] : q[1]) >> 8;\n"
                       "    $display(\"%h\", n);\n"
                       "    n = (!c ? q[0] : q[1]) >> 8;\n"
                       "    $display(\"%h\", n);\n"
                       "    n = (x ? q[0] : q[1]) >> 8;\n"
                       "    $display(\"%b\", n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "b\n2\nx01x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct UnchosenOperands {
  std::string_view chosen;
  std::string_view shown;
  std::string_view in_module;
  std::string_view in_method;
};

std::string ShownInEachPosition(const UnchosenOperands& operands,
                                std::string_view list) {
  std::string text;
  for (size_t at = 0; at < list.size();) {
    const size_t kEnd = std::min(list.find(';', at), list.size());
    const std::string_view kOperand = list.substr(at, kEnd - at);
    const std::string kFirst =
        std::format("(1 ? {} : {})", operands.chosen, kOperand);
    const std::string kSecond =
        std::format("(0 ? {} : {})", kOperand, operands.chosen);
    text += std::format(
        "    $display({});\n",
        EveryMarkReplaced(
            EveryMarkReplaced(std::string(operands.shown), "@1", kFirst), "@2",
            kSecond));
    at = kEnd + 1;
  }
  return text;
}

std::string UnchosenOperandDesign(const UnchosenOperands& operands,
                                  std::string_view type,
                                  std::string_view value) {
  constexpr std::string_view kDesign =
      "package pk;\n"
      "  TYPE v = VALUE;\n"
      "  parameter TYPE P = VALUE;\n"
      "endpackage\n"
      "interface bus; TYPE v = VALUE; endinterface\n"
      "module leaf; TYPE v = VALUE; endmodule\n"
      "class base; TYPE inherited = VALUE; endclass\n"
      "class C #(parameter TYPE H = VALUE) extends base;\n"
      "  typedef TYPE own_t;\n"
      "  localparam TYPE L = VALUE;\n"
      "  TYPE p = VALUE;\n"
      "  own_t o = VALUE;\n"
      "  static TYPE sp = VALUE;\n"
      "  TYPE arr [2];\n"
      "  TYPE q [$];\n"
      "  C next;\n"
      "  function TYPE f(); return p; endfunction\n"
      "  function void own();\n"
      "IN_METHOD  endfunction\n"
      "endclass\n"
      "class D #(type T = int);\n"
      "  T t;\n"
      "  function void own();\n"
      "IN_GENERIC  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  typedef TYPE named_t;\n"
      "  typedef struct { int n; TYPE v; TYPE arr [2]; TYPE q [$]; } rec;\n"
      "  parameter int ONE = 1;\n"
      "  TYPE x = VALUE;\n"
      "  TYPE fixed [2], grid [2][3], dyn [] = '{VALUE}, q [$] = '{VALUE};\n"
      "  TYPE aa [string], deep [string][int], rows [$][$], fq [2][$];\n"
      "  rec s, rs [$];\n"
      "  C h = new, none;\n"
      "  D #(TYPE) d = new;\n"
      "  leaf u();\n"
      "  bus i();\n"
      "  for (genvar g = 0; g < 2; g++) begin : gen\n"
      "    TYPE v = VALUE;\n"
      "  end\n"
      "  function TYPE f(); return x; endfunction\n"
      "  initial #1 begin\n"
      "IN_MODULE    h.own();\n"
      "    d.own();\n"
      "  end\n"
      "endmodule\n";
  std::string design(kDesign);
  design = EveryMarkReplaced(design, "IN_METHOD",
                             ShownInEachPosition(operands, operands.in_method));
  design = EveryMarkReplaced(design, "IN_GENERIC",
                             ShownInEachPosition(operands, "t;this.t"));
  design = EveryMarkReplaced(design, "IN_MODULE",
                             ShownInEachPosition(operands, operands.in_module));
  design = EveryMarkReplaced(design, "TYPE", type);
  return EveryMarkReplaced(design, "VALUE", value);
}

constexpr std::string_view kNamedInAModule =
    "x;pk::v;pk::P;u.v;i.v;gen[1].v;gen[ONE].v;$root.t.x;fixed[1];grid[1][2];"
    "dyn[0];q[0];aa[\"k\"];deep[\"k\"][1];rows[0][0];fq[1][0];s.v;s.arr[1];"
    "s.q[0];rs[0].v;h.p;h.o;h.inherited;h.arr[1];h.q[0];C#()::sp;h.sp;"
    "none.p;none.next.p;none.next.arr[0];f();h.f();none.f();h.f;none.f;q.pop_"
    "front();"
    "rows[0].pop_back();(x : x : x);named_t'(x)";
constexpr std::string_view kNamedInAMethod =
    "p;o;inherited;sp;arr[1];q[0];H;L;this.p;this.arr[0];super.inherited;"
    "next.p;f();this.f()";

size_t OperandCount(std::string_view list) {
  return static_cast<size_t>(std::ranges::count(list, ';')) + 1;
}

std::string LineForEach(std::string_view line,
                        const UnchosenOperands& operands) {
  const size_t kLines =
      OperandCount(operands.in_module) + OperandCount(operands.in_method) + 2;
  std::string lines;
  for (size_t i = 0; i < kLines; ++i) lines += line;
  return lines;
}

void ExpectEveryLine(std::string_view line, const UnchosenOperands& operands,
                     std::string_view type, std::string_view value) {
  SimFixture f;
  EXPECT_EQ(RunCapture(UnchosenOperandDesign(operands, type, value), f),
            LineForEach(line, operands));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalOperatorSim, ALiteralChosenBesideAStringIsAString) {
  constexpr UnchosenOperands kStrings = {
      .chosen = "\"b\"",
      .shown = "\"%b%b\", @1 < \"abc\", @2 < \"abc\"",
      .in_module = kNamedInAModule,
      .in_method = kNamedInAMethod};
  ExpectEveryLine("00\n", kStrings, "string", "\"wxyz\"");
  constexpr UnchosenOperands kStringResults = {
      .chosen = "\"b\"",
      .shown = "\"%b%b\", @1 < \"abc\", @2 < \"abc\"",
      .in_module =
          "x.toupper();x.substr(0, 1);x.tolower;$sformatf(\"%0d\", 1);"
          "{x, \"c\"};{\"c\", x};{2{x}};string'(24'h616263);"
          "(ONE ? x : \"c\");(ONE ? \"c\" : x);{\"c\", h.p}",
      .in_method = "p.toupper();{p, \"c\"}"};
  ExpectEveryLine("00\n", kStringResults, "string", "\"wxyz\"");
}

TEST(ConditionalOperatorSim, ALiteralChosenBesideAnIntegralValueIsIntegral) {
  constexpr UnchosenOperands kVectors = {
      .chosen = "\"b\"",
      .shown = "\"%b%b\", @1 < \"abc\", @2 < \"abc\"",
      .in_module =
          "x;h.p;s.v;q[0];f();{x, \"c\"};{2{x}};$bits(x);ONE;"
          "(ONE ? x : \"c\");none.p;"
          "q.size();d.t;d.t[0]",
      .in_method = "p;H;f()"};
  ExpectEveryLine("11\n", kVectors, "int", "5");
}

TEST(ConditionalOperatorSim, AnEnumNamesTypeIsStringThoughUnchosen) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  typedef enum {UP, DOWN} way;\n"
                 "  function string name(); return \"wxyz\"; endfunction\n"
                 "  function int len(); return 7; endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  typedef enum {RED, BLUE} color;\n"
                 "  color c = BLUE;\n"
                 "  int n = 3;\n"
                 "  C h = new;\n"
                 "  initial begin\n"
                 "    $display(\"%b\", (1 ? \"b\" : c.name()) < \"abc\");\n"
                 "    $display(\"%b\", (1 ? \"b\" : h.name()) < \"abc\");\n"
                 "    $display(\"%b\", (1 ? \"b\" : h.name) < \"abc\");\n"
                 "    $display(\"%b\", (1 ? \"b\" : h.len()) < \"abc\");\n"
                 "    $display(\"%b\", (1 ? \"b\" : C::DOWN) < \"abc\");\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0\n0\n0\n1\n1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalRealResult, AnIntegralChosenBesideARealIsReal) {
  constexpr UnchosenOperands kReals = {
      .chosen = "5",
      .shown = "\"%0.1f %0.1f\", @1 / 2, @2 / 2",
      .in_module = kNamedInAModule,
      .in_method = kNamedInAMethod};
  ExpectEveryLine("2.5 2.5\n", kReals, "real", "1.5");
  constexpr UnchosenOperands kRealResults = {
      .chosen = "5",
      .shown = "\"%0.1f %0.1f\", @1 / 2, @2 / 2",
      .in_module =
          "-x;(-h.p);x + 1;1 - s.v;real'(ONE);shortreal'(1);"
          "realtime'(1);2ns;"
          "$sqrt(4.0);(ONE ? 1 : x);(ONE ? x : 1)",
      .in_method = "-p;p * 2"};
  ExpectEveryLine("2.5 2.5\n", kRealResults, "real", "1.5");
}

TEST(ConditionalRealResult, AnIntegralChosenBesideACallOfAnyRealTypeIsReal) {
  constexpr UnchosenOperands kCalls = {
      .chosen = "5",
      .shown = "\"%0.1f %0.1f\", @1 / 2, @2 / 2",
      .in_module = "f();h.f();none.f();h.f;none.f",
      .in_method = "f();this.f()"};
  ExpectEveryLine("2.5 2.5\n", kCalls, "realtime", "1.5");
  ExpectEveryLine("2.5 2.5\n", kCalls, "shortreal", "1.5");
}

TEST(ConditionalRealResult, AnIntegralChosenBesideAnIntegralIsIntegral) {
  constexpr UnchosenOperands kIntegers = {
      .chosen = "5",
      .shown = "\"%0.1f %0.1f\", @1 / 2, @2 / 2",
      .in_module =
          "x;-x;h.p;s.v;f();int'(1.5);!1.5;1 + !1.5;(ONE ? 1 : x);"
          "$rtoi(1.5)",
      .in_method = "p;f();!1.5"};
  ExpectEveryLine("2.0 2.0\n", kIntegers, "int", "3");
}

}  // namespace
