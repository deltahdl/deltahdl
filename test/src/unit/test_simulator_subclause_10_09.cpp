#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <vector>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_string_var.h"
#include "parser/ast_expr.h"
#include "simulator/eval_array.h"
#include "simulator/evaluation.h"

using namespace delta;

namespace {

TEST(AssignmentPatternSimulation, PositionalTwoElements) {
  SimFixture f;
  auto* a = f.ctx.CreateVariable("a", 8);
  auto* b = f.ctx.CreateVariable("b", 8);
  a->value = MakeLogic4VecVal(f.arena, 8, 5);
  b->value = MakeLogic4VecVal(f.arena, 8, 10);
  auto* expr = ParseExprFrom("'{a, b}", f);
  ASSERT_NE(expr, nullptr);
  EXPECT_EQ(expr->kind, ExprKind::kAssignmentPattern);
  auto result = EvalExpr(expr, f.ctx, f.arena);

  EXPECT_EQ(result.width, 16u);
  EXPECT_EQ(result.ToUint64(), 0x050Au);
}

TEST(AssignmentPatternSimulation, PositionalThreeElements) {
  SimFixture f;
  auto* a = f.ctx.CreateVariable("a", 4);
  auto* b = f.ctx.CreateVariable("b", 4);
  auto* c = f.ctx.CreateVariable("c", 4);
  a->value = MakeLogic4VecVal(f.arena, 4, 1);
  b->value = MakeLogic4VecVal(f.arena, 4, 2);
  c->value = MakeLogic4VecVal(f.arena, 4, 3);
  auto* expr = ParseExprFrom("'{a, b, c}", f);
  auto result = EvalExpr(expr, f.ctx, f.arena);

  EXPECT_EQ(result.width, 12u);
  EXPECT_EQ(result.ToUint64(), 0x123u);
}

TEST(AssignmentPatternSimulation, SingleElement) {
  SimFixture f;
  auto* a = f.ctx.CreateVariable("a", 32);
  a->value = MakeLogic4VecVal(f.arena, 32, 42);
  auto* expr = ParseExprFrom("'{a}", f);
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 42u);
}

TEST(AssignmentPatternSimulation, EmptyPatternRejectedBeforeEvaluation) {
  SimFixture f;
  ParseExprFrom("'{}", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern needs at least one expression",
                            1, "10.9"));
}

TEST(AssignmentPatternSimulation, SizedLiterals) {
  SimFixture f;
  auto* expr = ParseExprFrom("'{32'd5, 32'd10}", f);
  ASSERT_NE(expr, nullptr);
  EXPECT_EQ(expr->kind, ExprKind::kAssignmentPattern);
  auto result = EvalExpr(expr, f.ctx, f.arena);

  EXPECT_EQ(result.width, 64u);
  uint64_t expected = (uint64_t{5} << 32U) | 10U;
  EXPECT_EQ(result.ToUint64(), expected);
}

TEST(AssignmentPatternSimulation, ReplicationPatternEvaluates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0][7:0] x;\n"
      "  initial begin\n"
      "    x = '{4{8'hAB}};\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABABABABu);
}

TEST(AssignmentPatternSimulation, IntegerAtomTypePatternEvaluates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int x;\n"
      "  initial begin\n"
      "    x = int'{42};\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(AssignmentPatternSimulation, LhsPositionalUnpackingTwoElements) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b; logic [1:0][7:0] v = 16'hABCD;\n"
      "  initial begin\n"
      "    '{a, b} = v;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), 0xABu);
  EXPECT_EQ(vb->value.ToUint64(), 0xCDu);
}

TEST(AssignmentPatternSimulation, TypedLhsPatternUnpacks) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    pair_t'{a, b} = 16'hABCD;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors) << "source reported an elaboration error";
  LowerAndRun(design, f);
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), 0xABu);
  EXPECT_EQ(vb->value.ToUint64(), 0xCDu);
}

TEST(AssignmentPatternSimulation, ByteTypePrefixEvaluates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  byte b;\n"
      "  initial begin\n"
      "    b = byte'{8'd42};\n"
      "  end\n"
      "endmodule\n",
      f, "b");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(AssignmentPatternSimulation, TypeReferencePrefixYieldsValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [1:0][7:0] x;\n"
      "  initial begin\n"
      "    x = type(x)'{8'd1, 8'd2};\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x0102u);
}

TEST(AssignmentPatternSimulation, StructTypePrefixYieldsValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = pair_t'{8'h12, 8'h34};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x1234u);
}

TEST(AssignmentPatternSimulation, TypedPatternExpressionAsOperandYieldsValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int x;\n"
      "  initial begin\n"
      "    x = int'{40} + 2;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(AssignmentPatternSimulation, PositionalPatternYieldsCorrectValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [1:0][7:0] x;\n"
      "  initial begin\n"
      "    x = '{8'hAB, 8'hCD};\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABCDu);
}

TEST(AssignmentPatternSimulation, SingleElementPositionalPattern) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [0:0][7:0] x;\n"
      "  initial begin\n"
      "    x = '{8'd42};\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(AssignmentPatternSimulation, FourElementPositionalPattern) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0][7:0] x;\n"
      "  initial begin\n"
      "    x = '{8'd1, 8'd2, 8'd3, 8'd4};\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x01020304u);
}

TEST(AssignmentPatternSimulation, PatternInConditionalBranch) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [1:0][7:0] x;\n"
      "  initial begin\n"
      "    if (1) x = '{8'd5, 8'd6};\n"
      "    else x = '{8'd0, 8'd0};\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 1286u);
}

TEST(AssignmentPatternSimulation, PatternInCaseItemBody) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] sel;\n"
      "  logic [1:0][7:0] x;\n"
      "  initial begin\n"
      "    sel = 8'd1;\n"
      "    case(sel)\n"
      "      8'd0: x = '{8'd0, 8'd0};\n"
      "      8'd1: x = '{8'd10, 8'd20};\n"
      "      default: x = '{8'd0, 8'd0};\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 2580u);
}

TEST(AssignmentPatternSimulation, PatternInForLoop) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [1:0][7:0] x;\n"
      "  initial begin\n"
      "    x = 16'd0;\n"
      "    for (int i = 0; i < 3; i = i + 1) begin\n"
      "      x = '{8'd7, 8'd8};\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 1800u);
}

TEST(AssignmentPatternSimulation, PositionalStringLiteralsSeedAStringQueue) {
  RunAndExpectStringQueue(
      "module t;\n"
      "  string SQ[$];\n"
      "  initial SQ = '{\"element 0\", \"element 1\"};\n"
      "endmodule\n",
      "SQ", {"element 0", "element 1"});
}

TEST(AssignmentPatternSimulation, SizeMismatchIsReportedAtTheConcatenation) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int a [0:2];\n"
      "  int b [0:2];\n"
      "  initial begin\n"
      "    a = {1, 2, 3};\n"
      "    b = {1, 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array concatenation size mismatch", 6,
                            "10.10"));
}

TEST(AssignmentPatternSim, PackedArrayPatternFillsEachElement) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef logic [1:0][3:0] T;\n"
      "  logic [7:0] z; logic [1:0][3:0] x; logic [2:0][7:0] y;\n"
      "  shortint v; logic [1:0][1:0][3:0] w;\n"
      "  initial begin\n"
      "    z = T'{1,2}; x = '{3,4}; y = '{8'h1, 2, 3};\n"
      "    v = shortint'({T'{1,2}, T'{3,4}});\n"
      "    w = '{'{1,2}, '{3,4}};\n"
      "    $display(\"%h %h %h %h %h\", z, x, y, v, w);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "12 34 010203 1234 1234\n");
}

TEST(AssignmentPatternSim, PatternFillsAPartSelectOfAPackedVectorBitByBit) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  logic [7:0] v = 8'h00;\n"
      "  initial begin\n"
      "    v[3:0] = '{1'b1, 1'b0, 1'b1, 1'b1};\n"
      "    v[7 -: 2] = '{1'b0, 1'b1};\n"
      "    $display(\"%b\", v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "01001011\n");
}

TEST(AssignmentPatternSim, PatternTargetDeconstructsAnUnpackedArray) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef byte U[3];\n"
      "  U A = '{1, 2, 3}; byte a, b, c; byte q[$] = '{7, 8, 9};\n"
      "  initial begin\n"
      "    U'{a, b, c} = A; $display(\"%0d %0d %0d\", a, b, c);\n"
      "    U'{c, a, b} = '{a+1, b+1, c+1};\n"
      "    $display(\"%0d %0d %0d\", a, b, c);\n"
      "    '{a, b, c} = q; $display(\"%0d %0d %0d\", a, b, c);\n"
      "    '{A[2], A[0], A[1]} = A;\n"
      "    $display(\"%0d %0d %0d\", A[0], A[1], A[2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 2 3\n3 4 2\n7 8 9\n2 3 1\n");
}

TEST(AssignmentPatternSim, TypedStructurePatternIsPackedWhereverWritten) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct packed {byte a; byte b;} st;\n"
      "  st s; st sq[$];\n"
      "  initial begin\n"
      "    s = st'{3,4};\n"
      "    $display(\"%h %h\", s, st'{3,4});\n"
      "    sq = {st'{1,2}, st'{3,4}};\n"
      "    $display(\"%0d %h %h\", sq.size(), sq[0], sq[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0304 0304\n2 0102 0304\n");
}

TEST(AssignmentPatternSim, TypeParameterPatternTakesTheParametersType) {
  struct Case {
    const char* src;
    const char* expected;
  };
  for (const auto& [kSrc, kExpected] :
       {Case{"typedef int pair_t [2];\n"
             "module t #(parameter type T = pair_t);\n"
             "  int x [2] = '{7, 8};\n"
             "  initial $display(\"%b %b\", T'{7, 8} == x, T'{7, 9} == x);\n"
             "endmodule\n",
             "1 0\n"},
        Case{"typedef struct { int a; int b; } st;\n"
             "module t #(parameter type T = st);\n"
             "  st s;\n"
             "  initial begin\n"
             "    s = T'{a: 1, b: 2};\n"
             "    $display(\"%0d %0d %0d\", s.a, s.b, T'{a: 3, b: 4}.b);\n"
             "  end\n"
             "endmodule\n",
             "1 2 4\n"},
        Case{"typedef struct packed { logic [3:0] a, b; } st;\n"
             "typedef struct packed { logic [7:0] a, b; } st2;\n"
             "module m #(parameter type T = st);\n"
             "  initial $display(\"%0d %h\", $bits(T'{1, 2}), T'{1, 2});\n"
             "endmodule\n"
             "module t; m #(.T(st2)) u(); endmodule\n",
             "16 0102\n"},
        Case{"typedef byte pair_t [2];\n"
             "module t #(parameter type T = pair_t);\n"
             "  byte a, b; byte r [2] = '{5, 6};\n"
             "  initial begin T'{a, b} = r; $display(\"%0d %0d\", a, b); "
             "end\n"
             "endmodule\n",
             "5 6\n"},
        Case{"class C #(type T = logic [1:0][7:0]);\n"
             "  function logic [15:0] f();\n"
             "    return T'{8'h12, 8'h34};\n"
             "  endfunction\n"
             "endclass\n"
             "module t;\n"
             "  C #() c;\n"
             "  initial begin c = new; $display(\"%h\", c.f()); end\n"
             "endmodule\n",
             "1234\n"}}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), kExpected) << kSrc;
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
  }
}

TEST(AssignmentPatternSim, DISABLED_SelfDeterminedPatternTakesThePrefixesType) {
  struct Case {
    const char* src;
    const char* expected;
  };
  for (const auto& [kSrc, kExpected] :
       {Case{"module t;\n"
             "  typedef logic [1:0][3:0] T2;\n"
             "  logic [1:0][3:0] v;\n"
             "  initial $display(\"%h %h %0d\", type(v)'{1, 2},\n"
             "                   type(T2)'{1, 2}, $bits(type(v)'{1, 2}));\n"
             "endmodule\n",
             "12 12 8\n"},
        Case{"module t;\n"
             "  typedef struct packed { logic [3:0] a, b; } st;\n"
             "  st x;\n"
             "  logic [15:0] c;\n"
             "  initial begin\n"
             "    c = {st'{1, 2}, type(x)'{3, 4}};\n"
             "    $display(\"%h %b\", c, type(x)'{3, 4} == 8'h34);\n"
             "  end\n"
             "endmodule\n",
             "1234 1\n"},
        Case{"module t;\n"
             "  typedef struct packed { logic [3:0] a, b; } st;\n"
             "  parameter type T = st;\n"
             "  localparam type L = st;\n"
             "  initial $display(\"%h %h\", T'{1, 2}, L'{3, 4});\n"
             "endmodule\n",
             "12 34\n"},
        Case{"package p;\n"
             "  parameter type PT = logic [1:0][3:0];\n"
             "endpackage\n"
             "module t;\n"
             "  initial $display(\"%h\", p::PT'{4'h5, 4'h6});\n"
             "endmodule\n",
             "56\n"},
        Case{"class C;\n"
             "  logic [1:0][3:0] v;\n"
             "  function void f(); $display(\"%h\", type(v)'{4'h3, 4'h4}); "
             "endfunction\n"
             "endclass\n"
             "module t;\n"
             "  C c;\n"
             "  initial begin c = new; c.f(); end\n"
             "endmodule\n",
             "34\n"},
        Case{"interface I #(parameter type T = logic [1:0][3:0]);\n"
             "  localparam type L = logic [1:0][3:0];\n"
             "  initial $display(\"%h %h\", T'{1, 2}, L'{3, 4});\n"
             "endinterface\n"
             "module t; I i(); endmodule\n",
             "12 34\n"},
        Case{"program P #(parameter type T = logic [1:0][3:0]);\n"
             "  localparam type L = logic [1:0][3:0];\n"
             "  initial $display(\"%h %h\", T'{1, 2}, L'{3, 4});\n"
             "endprogram\n"
             "module t; P p(); endmodule\n",
             "12 34\n"}}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), kExpected) << kSrc;
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
  }
}

struct PatternTargetCase {
  std::string target;
  std::string source;
  std::string shown;
};

void ExpectTargetsTake(const std::string& declarations,
                       const std::vector<PatternTargetCase>& cases) {
  for (const PatternTargetCase& c : cases) {
    for (const std::string kAssigned : {" = ", " <= "}) {
      SimFixture f;
      const std::string kSrc = std::format(
          "module t;\n  byte b = 9, c = 9, d = 9, e = 9;\n{}"
          "  initial begin\n    {}{}{};\n"
          "    #1 $display(\"%0d %0d %0d %0d\", b, c, d, e);\n"
          "  end\nendmodule\n",
          declarations, c.target, kAssigned, c.source);
      EXPECT_EQ(RunCapture(kSrc, f), c.shown + "\n") << kSrc;
      EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
    }
  }
}

TEST(PatternTargetSim, ItemsTakeTheElementsOfAKeyedArrayPattern) {
  ExpectTargetsTake("  typedef byte U [2];\n  typedef byte D [1:0];\n",
                    {{"U'{b, c}", "'{1: 8, 0: 2}", "2 8 9 9"},
                     {"D'{b, c}", "'{1: 8, 0: 2}", "8 2 9 9"},
                     {"D'{b, c}", "'{0: 2, 1: 8}", "8 2 9 9"},
                     {"U'{b, c}", "'{1: 7, default: 4}", "4 7 9 9"},
                     {"U'{b, c}", "'{byte: 6, 0: 5}", "5 6 9 9"},
                     {"U'{b, c}", "U'{1: 8, 0: 2}", "2 8 9 9"},
                     {"'{b, c}", "U'{1: 8, 0: 2}", "2 8 9 9"}});
}

TEST(PatternTargetSim, ItemsTakeTheMembersOfAKeyedStructurePattern) {
  for (const std::string kPacked : {"", "packed "}) {
    ExpectTargetsTake(
        std::format("  typedef struct {0}{{ byte x; byte y; }} S;\n"
                    "  typedef struct {0}{{ S s; byte z; }} N;\n",
                    kPacked),
        {{"S'{b, c}", "'{y: 2, x: 1}", "1 2 9 9"},
         {"S'{b, c}", "'{y: 3, default: 4}", "4 3 9 9"},
         {"S'{b, c}", "'{byte: 6, x: 5}", "5 6 9 9"},
         {"S'{b, c}", "S'{y: 2, x: 1}", "1 2 9 9"},
         {"'{b, c}", "S'{y: 2, x: 1}", "1 2 9 9"},
         {"N'{'{b, c}, d}", "'{'{y: 2, x: 1}, 3}", "1 2 3 9"},
         {"N'{S'{b, c}, d}", "'{z: 3, s: '{y: 2, x: 1}}", "1 2 3 9"}});
  }
}

TEST(PatternTargetSim, ItemsTakeTheItemsOfAPatternWrittenByPosition) {
  ExpectTargetsTake(
      "  typedef byte U [2];\n"
      "  typedef struct { byte x; byte y; } S;\n"
      "  typedef struct packed { byte x; byte y; } P;\n"
      "  typedef struct packed { P p; byte z; } Q;\n"
      "  byte n = -2;\n",
      {{"U'{b, c}", "'{8, 2}", "8 2 9 9"},
       {"S'{b, c}", "'{8, 2}", "8 2 9 9"},
       {"U'{b, c}", "'{2{7}}", "7 7 9 9"},
       {"U'{c, b}", "'{b + 1, c + 2}", "11 10 9 9"},
       {"'{b, c}", "U'{8, 2}", "8 2 9 9"},
       {"'{b, c}", "S'{8, 2}", "8 2 9 9"},
       {"Q'{'{b, c}, d}", "'{'{4, 5}, 6}", "4 5 6 9"},
       {"Q'{P'{b, c}, d}", "'{16'h0405, 6}", "4 5 6 9"},
       {"Q'{'{b, c}, d}", "'{n, 3}", "-1 -2 3 9"}});
}

TEST(PatternTargetSim, ItemsTakeTheElementsOfEveryArray) {
  ExpectTargetsTake(
      "  typedef byte U [2];\n"
      "  U arr = '{11, 12}, other = '{13, 14};\n"
      "  byte w [4] = '{5, 6, 7, 8};\n"
      "  byte m [2][2] = '{'{1, 2}, '{3, 4}};\n"
      "  byte q [$] = '{21, 22};\n"
      "  byte lq [$] = '{31, 32, 33};\n"
      "  struct { byte v [2]; } s = '{'{15, 16}};\n"
      "  class C; byte p [2] = '{17, 18}; endclass\n"
      "  C o = new;\n"
      "  bit k = 0;\n"
      "  function U f(); return '{19, 20}; endfunction\n",
      {{"'{b, c}", "arr", "11 12 9 9"},
       {"U'{b, c}", "arr", "11 12 9 9"},
       {"'{b, c}", "q", "21 22 9 9"},
       {"'{b, c}", "lq[1:2]", "32 33 9 9"},
       {"'{b, c}", "w[1:2]", "6 7 9 9"},
       {"'{b, c}", "m[1]", "3 4 9 9"},
       {"'{b, c}", "s.v", "15 16 9 9"},
       {"'{b, c}", "o.p", "17 18 9 9"},
       {"'{b, c}", "f()", "19 20 9 9"},
       {"'{b, c}", "k ? arr : other", "13 14 9 9"},
       {"'{b, c}", "w.find with (item > 6)", "7 8 9 9"},
       {"'{b, c}", "U'(16'h0203)", "2 3 9 9"}});
}

TEST(PatternTargetSim, NestedItemsTakeTheElementsOfTheRows) {
  const std::string kUntyped = "'{'{b, c}, '{d, e}}";
  ExpectTargetsTake(
      "  typedef byte U [2];\n"
      "  typedef byte M [2][2];\n"
      "  M m = '{'{1, 2}, '{3, 4}};\n"
      "  U rq [$] = '{'{1, 2}, '{3, 4}, '{5, 6}};\n"
      "  U tq [$] = '{'{7, 8}, '{5, 6}};\n"
      "  byte fq [2][$] = '{'{2, 1}, '{4, 3}};\n"
      "  byte dq [$][$][$] = '{'{'{1, 3}, '{5, 7}}};\n"
      "  U nq [] = new[2];\n"
      "  class C;\n"
      "    byte cm [2][2] = '{'{6, 5}, '{4, 3}};\n"
      "    byte cq [2][$] = '{'{5, 6}, '{7, 8}};\n"
      "  endclass\n"
      "  C o = new;\n",
      {{kUntyped, "m", "1 2 3 4"},
       {"M'{U'{b, c}, U'{d, e}}", "m", "1 2 3 4"},
       {"M'{'{b, c}, '{d, e}}", "'{'{5, 6}, '{7, 8}}", "5 6 7 8"},
       {"M'{'{b, c}, '{d, e}}", "'{1: '{5, 6}, 0: '{7, 8}}", "7 8 5 6"},
       {kUntyped, "tq", "7 8 5 6"},
       {kUntyped, "rq[1:2]", "3 4 5 6"},
       {kUntyped, "fq", "2 1 4 3"},
       {kUntyped, "dq[0]", "1 3 5 7"},
       {kUntyped, "nq", "0 0 0 0"},
       {kUntyped, "o.cm", "6 5 4 3"},
       {kUntyped, "o.cq", "5 6 7 8"}});
}

TEST(PatternTargetSim, AnItemIsEvaluatedAtTheWidthOfItsElement) {
  for (const std::string kAssigned : {" = ", " <= "}) {
    SimFixture f;
    const std::string kSrc =
        "module t;\n"
        "  typedef logic [8:0] U [2];\n"
        "  logic [7:0] x = 200, y = 100;\n"
        "  logic [8:0] p, q;\n"
        "  initial begin\n"
        "    U'{p, q}" +
        kAssigned +
        "'{x + y, y};\n"
        "    #1 $display(\"%0d %0d\", p, q);\n"
        "  end\n"
        "endmodule\n";
    EXPECT_EQ(RunCapture(kSrc, f), "300 100\n") << kSrc;
  }
}

TEST(PatternTargetSim, EveryFormOfItemTakesItsElement) {
  for (const std::string kAssigned : {" = ", " <= "}) {
    SimFixture f;
    const std::string kSrc =
        "module t;\n"
        "  typedef byte F [5];\n"
        "  byte w [2], b;\n"
        "  logic [15:0] v = 0;\n"
        "  struct { byte x; } sa [2];\n"
        "  struct packed { byte hi; byte lo; } p;\n"
        "  initial begin\n"
        "    F'{w[1], v[15:8], sa[0].x, p.lo, b}" +
        kAssigned +
        "'{4: 5, 0: 1, 1: 2, 2: 3, 3: 4};\n"
        "    #1 $display(\"%0d %0d %0d %0d %0d %0d\", w[1], v[15:8], v[7:0],\n"
        "                sa[0].x, p.lo, b);\n"
        "  end\n"
        "endmodule\n";
    EXPECT_EQ(RunCapture(kSrc, f), "1 2 0 3 4 5\n") << kSrc;
  }
}

TEST(PatternTargetSim, AnIndexOnTheLeftIsEvaluatedOnce) {
  struct Case {
    std::string assigned;
    std::string shown;
  };
  for (const auto& [kText, kShown] :
       {Case{"U'{w[idx()], c} = '{5, 6}", "1 9 5 6\n"},
        Case{"U'{w[idx()], c} <= '{5, 6}", "1 9 5 6\n"},
        Case{"'{w[idx()], c} = arr", "1 9 11 12\n"},
        Case{"'{w[idx()], c} <= arr", "1 9 11 12\n"}}) {
    SimFixture f;
    const std::string kSrc =
        "module t;\n"
        "  typedef byte U [2];\n"
        "  U arr = '{11, 12}, w = '{9, 9};\n"
        "  byte c;\n"
        "  int calls = 0;\n"
        "  function int idx(); calls++; return 1; endfunction\n"
        "  initial begin\n"
        "    " +
        kText +
        ";\n"
        "    #1 $display(\"%0d %0d %0d %0d\", calls, w[0], w[1], c);\n"
        "  end\n"
        "endmodule\n";
    EXPECT_EQ(RunCapture(kSrc, f), kShown) << kSrc;
  }
}

TEST(PatternTargetSim, ItemsAndElementsOfAnotherNumberAreReported) {
  SimFixture f;
  const std::string kSrc =
      "module t;\n"
      "  typedef byte U [2];\n"
      "  byte b = 9, c = 9;\n"
      "  byte q [$] = '{1, 2, 3};\n"
      "  initial begin\n"
      "    '{b, c} = q;\n"
      "    '{b, c} <= q;\n"
      "    U'{b, c} = '{4, 5, 6};\n"
      "    #1 $display(\"%0d %0d\", b, c);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f), "9 9\n");
  for (uint32_t line : {6u, 7u, 8u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "an assignment pattern of 2 items on the left "
                              "cannot take the 3 elements of the right side",
                              line, "10.9.1"));
  }
}

TEST(PatternTargetSim, ADelayedStoreTakesTheElementsReadBeforeTheDelay) {
  SimFixture f;
  const std::string kShow = " $display(\"%0d %0d\", b, c);\n";
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef byte U [2];\n"
                       "  U arr = '{1, 2};\n"
                       "  byte b = 9, c = 9;\n"
                       "  bit k = 0;\n"
                       "  int d = -1;\n"
                       "  initial begin\n"
                       "    '{b, c} <= #2 arr;\n"
                       "    arr = '{3, 4};\n"
                       "    #1" +
                           kShow + "    #2" + kShow +
                           "    U'{b, c} <= @(posedge k) '{1: 6, 0: 5};\n"
                           "    #1" +
                           kShow + "    k = 1;\n    #1" + kShow +
                           "    '{b, c} <= #(d) arr;\n"
                           "    #1" +
                           kShow + "  end\nendmodule\n",
                       f),
            "9 9\n1 2\n1 2\n5 6\n5 6\n");
}

TEST(PatternTargetSim, ItemsAreTakenInEverySubroutine) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef byte U [2];\n"
                       "  U arr = '{11, 12};\n"
                       "  function void f();\n"
                       "    byte a, b;\n"
                       "    U'{a, b} = '{1: 8, 0: 2};\n"
                       "    $display(\"%0d %0d\", a, b);\n"
                       "  endfunction\n"
                       "  task automatic g();\n"
                       "    typedef byte L [2];\n"
                       "    byte a, b;\n"
                       "    L'{a, b} = '{1: 7, 0: 3};\n"
                       "    $display(\"%0d %0d\", a, b);\n"
                       "  endtask\n"
                       "  task h();\n"
                       "    byte a, b;\n"
                       "    U'{a, b} <= '{1: 5, 0: 1};\n"
                       "    #1 $display(\"%0d %0d\", a, b);\n"
                       "  endtask\n"
                       "  class C;\n"
                       "    byte a, b;\n"
                       "    function void now();\n"
                       "      U'{a, b} = '{1: 6, 0: 4};\n"
                       "      $display(\"%0d %0d\", a, b);\n"
                       "      '{a, b} = arr;\n"
                       "      $display(\"%0d %0d\", a, b);\n"
                       "    endfunction\n"
                       "    task later();\n"
                       "      U'{a, b} <= '{1: 9, 0: 5};\n"
                       "      #1 $display(\"%0d %0d\", a, b);\n"
                       "    endtask\n"
                       "  endclass\n"
                       "  C o = new;\n"
                       "  initial begin\n"
                       "    f();\n"
                       "    g();\n"
                       "    h();\n"
                       "    o.now();\n"
                       "    o.later();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 8\n3 7\n1 5\n4 6\n11 12\n5 9\n");
}

struct StoredBytes {
  std::string declarations;
  std::string shown;
  std::vector<std::string> operators = {" = ", " <= "};
};

void ExpectArraysTake(const StoredBytes& stored,
                      const std::vector<PatternTargetCase>& cases) {
  for (const PatternTargetCase& c : cases) {
    for (const std::string& assigned : stored.operators) {
      SimFixture f;
      const std::string kSrc = std::format(
          "module t;\n"
          "  typedef byte U [2];\n"
          "  typedef byte M [2][2];\n"
          "  typedef struct {{ byte a [2]; byte b; }} T;\n"
          "  M m = '{{'{{1, 2}}, '{{3, 4}}}};\n"
          "  U r0 = '{{9, 9}}, r1 = '{{9, 9}};\n"
          "  byte b = 9;\n{}"
          "  initial begin\n    {}{}{};\n"
          "    #1 $display(\"%0d %0d %0d %0d %0d\", {});\n"
          "  end\nendmodule\n",
          stored.declarations, c.target, assigned, c.source, stored.shown);
      EXPECT_EQ(RunCapture(kSrc, f), std::format("{}\n", c.shown)) << kSrc;
      EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
    }
  }
}

TEST(PatternTargetSim, AnArrayTakesTheRowOfItsPlace) {
  ExpectArraysTake(
      {.declarations = "  U rq [$] = '{'{5, 6}, '{7, 8}};\n"
                       "  byte down [2][1:0] = '{'{5, 6}, '{7, 8}};\n",
       .shown = "r0[0], r0[1], r1[0], r1[1], b"},
      {{"'{r0, r1}", "m", "1 2 3 4 9"},
       {"M'{r0, r1}", "m", "1 2 3 4 9"},
       {"'{r0, r1}", "rq", "5 6 7 8 9"},
       {"'{r0, r1}", "down", "5 6 7 8 9"},
       {"M'{r0, r1}", "down", "5 6 7 8 9"},
       {"M'{r0, r1}", "'{'{5, 6}, '{7, 8}}", "5 6 7 8 9"},
       {"M'{r0, r1}", "'{1: '{5, 6}, 0: '{7, 8}}", "7 8 5 6 9"},
       {"M'{r0, r1}", "'{r1, m[1]}", "9 9 3 4 9"},
       {"M'{r0, '{b, r1[0]}}", "m", "1 2 4 9 3"}});
}

TEST(PatternTargetSim, AnArrayTakesTheMemberOfItsPlace) {
  ExpectArraysTake(
      {.declarations = "  T s = '{'{5, 6}, 7};\n"
                       "  T ts [2] = '{'{'{1, 2}, 3}, '{'{4, 5}, 6}};\n"
                       "  byte c;\n",
       .shown = "r0[0], r0[1], r1[0], r1[1], b"},
      {{"T'{r0, b}", "s", "5 6 9 9 7"},
       {"'{r1, b}", "s", "9 9 5 6 7"},
       {"T'{r0, b}", "'{'{4, 5}, 3}", "4 5 9 9 3"},
       {"T'{r0, b}", "'{b: 3, a: '{4, 5}}", "4 5 9 9 3"},
       {"'{'{r0, b}, '{r1, c}}", "ts", "1 2 4 5 3"}});
}

TEST(PatternTargetSim, AnArrayOfRowsTakesAnElementOfThreeDimensions) {
  const std::string kDeclared =
      "  typedef byte C [2][2][2];\n"
      "  C cube = '{'{'{1, 2}, '{3, 4}}, '{'{5, 6}, '{7, 8}}};\n"
      "  M x, y;\n";
  ExpectArraysTake({.declarations = kDeclared,
                    .shown = "x[0][1], x[1][0], y[0][0], y[1][1], b"},
                   {{"C'{x, y}", "cube", "2 3 5 8 9"}});
  ExpectArraysTake(
      {.declarations = kDeclared, .shown = "x[0][1], x[1][0], r0[0], r1[1], b"},
      {{"'{x, '{r0, r1}}", "cube", "2 3 5 8 9"}});
}

struct ArrayItem {
  std::string declarations;
  std::string item;
  std::string elements;
};

TEST(PatternTargetSim, EveryFormOfFixedSizeArrayTakesARow) {
  const std::string kClass =
      "  class K;\n"
      "    byte v [2], g [2][2], n [-1:-2];\n"
      "    static byte s [2];\n"
      "  endclass\n"
      "  K o = new;\n";
  const std::string kLong = "  byte w [4];\n  int i = 1, j = 2;\n";
  for (const ArrayItem& array : std::vector<ArrayItem>{
           {"  byte x [2][2];\n", "x[1]", "x[1][0], x[1][1]"},
           {"  byte x [1:0];\n", "x", "x[1], x[0]"},
           {"  byte x [-2:-1];\n", "x", "x[-2], x[-1]"},
           {"  byte x [-1:-2];\n", "x", "x[-1], x[-2]"},
           {kLong, "w[1:2]", "w[1], w[2]"},
           {kLong, "w[i +: 2]", "w[1], w[2]"},
           {kLong, "w[j -: 2]", "w[1], w[2]"},
           {"  byte w [3:0];\n", "w[2:1]", "w[2], w[1]"},
           {"  struct { int n; byte v [2]; } p;\n", "p.v", "p.v[0], p.v[1]"},
           {"  struct { byte v [1:0]; } p;\n", "p.v", "p.v[1], p.v[0]"},
           {"  struct { int n; byte v [2]; } p [2];\n", "p[1].v",
            "p[1].v[0], p[1].v[1]"},
           {kClass, "o.v", "o.v[0], o.v[1]"},
           {kClass, "o.n", "o.n[-1], o.n[-2]"},
           {kClass, "o.g[1]", "o.g[1][0], o.g[1][1]"},
           {kClass, "K::s", "K::s[0], K::s[1]"}}) {
    ExpectArraysTake(
        {.declarations = array.declarations,
         .shown = std::format("{}, r1[0], r1[1], b", array.elements)},
        {{std::format("'{{{}, r1}}", array.item), "m", "1 2 3 4 9"}});
  }
}

TEST(PatternTargetSim, ARowOfAnArraySizedAtRunTimeTakesARow) {
  const std::string kClass =
      "  class K;\n"
      "    byte q [$][2], h [string][2];\n"
      "    function new(); q.push_back('{9, 9}); endfunction\n"
      "  endclass\n"
      "  K o = new;\n";
  for (const ArrayItem& array : std::vector<ArrayItem>{
           {"  U x [$] = '{'{9, 9}};\n", "x[0]", "x[0][0], x[0][1]"},
           {"  U x [] = new[1];\n", "x[0]", "x[0][0], x[0][1]"},
           {"  byte x [string][2];\n", "x[\"k\"]", "x[\"k\"][0], x[\"k\"][1]"},
           {kClass, "o.q[0]", "o.q[0][0], o.q[0][1]"},
           {kClass, "o.h[\"k\"]", "o.h[\"k\"][0], o.h[\"k\"][1]"}}) {
    ExpectArraysTake(
        {.declarations = array.declarations,
         .shown = std::format("{}, r1[0], r1[1], b", array.elements),
         .operators = {" = "}},
        {{std::format("'{{{}, r1}}", array.item), "m", "1 2 3 4 9"}});
  }
}

TEST(PatternTargetSim, AnIndexOfAnArrayOnTheLeftIsEvaluatedOnce) {
  const std::string kDeclared =
      "  byte g [2][2], w [4];\n"
      "  T s = '{'{5, 6}, 7};\n"
      "  int calls = 0;\n"
      "  function int idx(); calls++; return 1; endfunction\n";
  ExpectArraysTake({.declarations = kDeclared,
                    .shown = "calls, g[1][0], g[1][1], w[1], w[2]"},
                   {{"'{g[idx()], r1}", "m", "1 1 2 0 0"},
                    {"'{w[idx() +: 2], r1}", "m", "1 0 0 1 2"},
                    {"M'{g[idx()], r1}", "'{'{5, 6}, '{7, 8}}", "1 5 6 0 0"},
                    {"T'{g[idx()], b}", "s", "1 5 6 0 0"}});
}

TEST(PatternTargetSim, ArraysAreTakenInEverySubroutine) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef byte M [2][2];\n"
                       "  M m = '{'{1, 2}, '{3, 4}};\n"
                       "  function automatic void f();\n"
                       "    byte a [2], b [2];\n"
                       "    M'{a, b} = m;\n"
                       "    $display(\"%0d %0d %0d %0d\", a[0], a[1], b[0],\n"
                       "             b[1]);\n"
                       "  endfunction\n"
                       "  task g();\n"
                       "    byte a [2], b [2];\n"
                       "    '{b, a} <= m;\n"
                       "    #1 $display(\"%0d %0d %0d %0d\", a[0], a[1],\n"
                       "                b[0], b[1]);\n"
                       "  endtask\n"
                       "  class C;\n"
                       "    byte a [2], b [2];\n"
                       "    function void now();\n"
                       "      '{a, b} = m;\n"
                       "      $display(\"%0d %0d\", a[1], b[0]);\n"
                       "    endfunction\n"
                       "    task later();\n"
                       "      '{b, a} <= m;\n"
                       "      #1 $display(\"%0d %0d\", a[1], b[0]);\n"
                       "    endtask\n"
                       "  endclass\n"
                       "  C o = new;\n"
                       "  initial begin\n"
                       "    f();\n"
                       "    g();\n"
                       "    o.now();\n"
                       "    o.later();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2 3 4\n3 4 1 2\n2 3\n4 1\n");
}

}  // namespace
