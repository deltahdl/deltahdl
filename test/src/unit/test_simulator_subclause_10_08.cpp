#include <gtest/gtest.h>

#include <string>
#include <utility>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(AssignmentLikeContextSim, ProceduralAssignExtendsInAssignLikeContext) {
  SimFixture f;
  auto* wide = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] wide;\n"
      "  initial begin\n"
      "    wide = 4'hA;\n"
      "  end\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(wide, nullptr);
  EXPECT_EQ(wide->value.ToUint64(), 0x000Au);
}

TEST(AssignmentLikeContextSim, NBAAssignLikeContext) {
  SimFixture f;
  auto* narrow = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] narrow;\n"
      "  initial narrow <= 8'hFF;\n"
      "endmodule\n",
      f, "narrow");
  ASSERT_NE(narrow, nullptr);
  EXPECT_EQ(narrow->value.ToUint64(), 0xFu);
}

TEST(AssignmentLikeContextSim, ContAssignExtendsInAssignLikeContext) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [15:0] result;\n"
                      "  logic [3:0] narrow = 4'hA;\n"
                      "  assign result = narrow;\n"
                      "endmodule\n",
                      "result"),
            0x000Au);
}

TEST(AssignmentLikeContextSim, ContAssignTruncatesInAssignLikeContext) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [3:0] result;\n"
                      "  logic [15:0] wide = 16'hCAFE;\n"
                      "  assign result = wide;\n"
                      "endmodule\n",
                      "result"),
            0xEu);
}

TEST(AssignmentLikeContextSim, ParameterExplicitTypeTruncatesValue) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  parameter logic [7:0] P = 16'hCAFE;\n"
                      "  logic [7:0] result;\n"
                      "  initial result = P;\n"
                      "endmodule\n",
                      "result"),
            0xFEu);
}

TEST(AssignmentLikeContextSim, ParameterExplicitTypeExtendsValue) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  parameter logic [15:0] P = 4'hA;\n"
                      "  logic [15:0] result;\n"
                      "  initial result = P;\n"
                      "endmodule\n",
                      "result"),
            0x000Au);
}

TEST(AssignmentLikeContextSim, ParameterOverrideInInstanceTruncates) {
  EXPECT_EQ(
      RunAndGet(
          "module inner #(parameter logic [7:0] P = 0)(output logic [7:0] o);\n"
          "  assign o = P;\n"
          "endmodule\n"
          "module t;\n"
          "  logic [7:0] result;\n"
          "  inner #(.P(16'hCAFE)) u(.o(result));\n"
          "endmodule\n",
          "result"),
      0xFEu);
}

TEST(AssignmentLikeContextSim, OutputPortAssignLikeContext) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module inner(output logic [3:0] o);\n"
      "  initial o = 4'hA;\n"
      "endmodule\n"
      "module t;\n"
      "  logic [7:0] wide;\n"
      "  inner u(.o(wide));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();

  auto* wide = f.ctx.FindVariable("wide");
  if (wide) {
    EXPECT_EQ(wide->value.ToUint64() & 0xFU, 0xAu);
  }
}

TEST(AssignmentLikeContextSim, InputPortConnectionTruncates) {
  EXPECT_EQ(
      RunAndGet("module inner(input logic [3:0] i, output logic [3:0] o);\n"
                "  assign o = i;\n"
                "endmodule\n"
                "module t;\n"
                "  logic [7:0] wide = 8'hAB;\n"
                "  logic [3:0] result;\n"
                "  inner u(.i(wide), .o(result));\n"
                "endmodule\n",
                "result"),
      0xBu);
}

TEST(AssignmentLikeContextSim, SubroutineArgAssignLikeContext) {
  SimFixture f;
  auto* result = RunAndFindVar(
      "module t;\n"
      "  function logic [7:0] trunc(logic [7:0] x);\n"
      "    return x;\n"
      "  endfunction\n"
      "  logic [7:0] result;\n"
      "  initial result = trunc(16'hCAFE);\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(result, nullptr);

  EXPECT_EQ(result->value.ToUint64(), 0xFEu);
}

TEST(AssignmentLikeContextSim, OutputArgTruncatesInAssignLikeContext) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  task set_val(output logic [7:0] o);\n"
                      "    o = 16'hCAFE;\n"
                      "  endtask\n"
                      "  logic [7:0] result;\n"
                      "  initial set_val(result);\n"
                      "endmodule\n",
                      "result"),
            0xFEu);
}

TEST(AssignmentLikeContextSim, InoutArgTruncatesInAssignLikeContext) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  task modify(inout logic [7:0] x);\n"
                      "    x = 16'hCAFE;\n"
                      "  endtask\n"
                      "  logic [7:0] result;\n"
                      "  initial begin\n"
                      "    result = 0;\n"
                      "    modify(result);\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            0xFEu);
}

TEST(AssignmentLikeContextSim, ReturnStatementAssignLikeContext) {
  SimFixture f;
  auto* result = RunAndFindVar(
      "module t;\n"
      "  function logic [7:0] get_val();\n"
      "    return 32'hABCD;\n"
      "  endfunction\n"
      "  logic [7:0] result;\n"
      "  initial result = get_val();\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(result, nullptr);
  EXPECT_EQ(result->value.ToUint64(), 0xCDu);
}

TEST(AssignmentLikeContextSim, TaggedUnionExprTruncatesInAssignLikeContext) {
  EXPECT_EQ(
      RunAndGet(
          "module t;\n"
          "  typedef union tagged { logic [7:0] Small; logic [15:0] Big; } U;\n"
          "  U u;\n"
          "  int result;\n"
          "  initial begin\n"
          "    u = tagged Small (16'hCAFE);\n"
          "    result = u.Small;\n"
          "  end\n"
          "endmodule\n",
          "result"),
      0xFEu);
}

TEST(AssignmentLikeContextSim, ParenExprInAssignLikeContext) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  initial a = (16'hDEAD);\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 0xADu);
}

TEST(AssignmentLikeContextSim, ConditionalExprInAssignLikeContext) {
  SimFixture f;
  auto* result = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] result;\n"
      "  logic sel = 1;\n"
      "  initial result = sel ? 16'hCAFE : 16'hBEEF;\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(result, nullptr);

  EXPECT_EQ(result->value.ToUint64(), 0xFEu);
}

TEST(AssignmentLikeContextSim, MintypMaxTruncatesInAssignLikeContext) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [7:0] result;\n"
                      "  initial result = (16'hDEAD : 16'hBEEF : 16'hCAFE);\n"
                      "endmodule\n",
                      "result"),
            0xEFu);
}

TEST(AssignmentLikeContextSim, NestedParenInConditionalPropagatesContext) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [7:0] result;\n"
                      "  logic sel = 1;\n"
                      "  initial result = sel ? (16'hCAFE) : (16'hBEEF);\n"
                      "endmodule\n",
                      "result"),
            0xFEu);
}

TEST(AssignmentLikeContextSim, NondefaultCorrespondenceTruncatesToFieldWidth) {
  EXPECT_EQ(
      RunAndGet(
          "module t;\n"
          "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
          "  ab_t s;\n"
          "  logic [7:0] result;\n"
          "  initial begin\n"
          "    s = '{a: 16'hCAFE, b: 8'h22};\n"
          "    result = s.a;\n"
          "  end\n"
          "endmodule\n",
          "result"),
      0xFEu);
}

TEST(AssignmentLikeContextSim, StaticCastTruncatesInAssignLikeContext) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [7:0] result;\n"
                      "  initial result = 8'(16'hCAFE);\n"
                      "endmodule\n",
                      "result"),
            0xFEu);
}

TEST(AssignmentLikeContextSim, StaticCastExtendsInAssignLikeContext) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  logic [15:0] result;\n"
                      "  initial result = 16'(4'hA);\n"
                      "endmodule\n",
                      "result"),
            0x000Au);
}

TEST(AssignmentLikeContextSim, PatternOnOutputPortReceivesMembers) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "module sub(output pair_t p);\n"
      "  assign p = '{8'h12, 8'h34};\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] x, y;\n"
      "  sub u(.p('{x, y}));\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);
  auto* y = f.ctx.FindVariable("y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(x->value.ToUint64(), 0x12u);
  EXPECT_EQ(y->value.ToUint64(), 0x34u);
}

TEST(AssignmentLikeContextSim, PatternOnOutputArgumentReceivesMembers) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "typedef struct { logic [7:0] a, b; } ab_t;\n"
      "module m;\n"
      "  task automatic t(output ab_t s); s = '{8'h1, 8'h2}; endtask\n"
      "  logic [7:0] x, y;\n"
      "  initial t('{x, y});\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);
  auto* y = f.ctx.FindVariable("y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(x->value.ToUint64(), 1u);
  EXPECT_EQ(y->value.ToUint64(), 2u);
}

TEST(AssignmentLikeContextSim, PatternOverridesStructureParameter) {
  SimFixture f;
  RunAndFindVar(
      "typedef struct packed { logic [7:0] a, b; } ab_t;\n"
      "module sub #(parameter ab_t P = '{8'h11, 8'h22});\n"
      "  ab_t q;\n"
      "  initial q = P;\n"
      "endmodule\n"
      "module top;\n"
      "  sub #(.P('{8'h33, 8'h44})) u();\n"
      "  sub d();\n"
      "endmodule\n",
      f, "u.q");
  auto* q = f.ctx.FindVariable("u.q");
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(q->value.ToUint64(), 0x3344u);
  auto* kept = f.ctx.FindVariable("d.q");
  ASSERT_NE(kept, nullptr);
  EXPECT_EQ(kept->value.ToUint64(), 0x1122u);
}

TEST(AssignmentLikeContextSim, ClassScopeOverrideTruncatesAndTypesAPattern) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C #(parameter logic [7:0] P = 0); endclass\n"
                       "class C2 #(parameter int P[2] = '{0, 0}); endclass\n"
                       "module t;\n"
                       "  initial $display(\"%h %0d\", C#(9'h1FF)::P,\n"
                       "                   C2#('{1, 2})::P[1]);\n"
                       "endmodule\n",
                       f),
            "ff 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     ClassParameterValueAndOverrideTakeTheDeclaredType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class K #(parameter logic signed [7:0] P = 4'sb1000,\n"
                       "          parameter logic [3:0] R = 8'hAB);\n"
                       "endclass\n"
                       "module t;\n"
                       "  initial $display(\"%h %h %h %h\", K#()::P, K#()::R,\n"
                       "                   K#(12'hABC)::P, K#(.R(2'b11))::R);\n"
                       "endmodule\n",
                       f),
            "f8 b bc 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim, InterfaceParameterValueAndOverrideTakeTheType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface I #(parameter logic [3:0] P = 8'hAB,\n"
                       "             parameter int Q[2] = '{3, 4});\n"
                       "endinterface\n"
                       "module t;\n"
                       "  I u1(); I #(.P(9'h1F7), .Q('{5, 6})) u2();\n"
                       "  initial $display(\"%h %0d %h %0d\", u1.P, u1.Q[1], "
                       "u2.P, u2.Q[1]);\n"
                       "endmodule\n",
                       f),
            "b 4 7 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim, ProgramParameterValueAndOverrideTakeTheType) {
  for (const auto& [kInstance, kExpected] :
       {std::pair{"  pr q();\n", "d 8\n"},
        std::pair{"  pr #(.P(12'h0E9), .Q('{1, 9})) q();\n", "9 9\n"}}) {
    const std::string kSrc =
        std::string(
            "program pr #(parameter logic [3:0] P = 8'hCD,\n"
            "             parameter int Q[2] = '{7, 8});\n"
            "  initial $display(\"%h %0d\", P, Q[1]);\n"
            "endprogram\n"
            "module t;\n") +
        kInstance + "endmodule\n";
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), kExpected) << kSrc;
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
  }
}

TEST(AssignmentLikeContextSim,
     InterfaceAndProgramPortConnectionsTruncateAndExtend) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("interface J(input logic [3:0] a, output logic [7:0] b);\n"
                 "  assign b = {4'hF, a};\n"
                 "endinterface\n"
                 "program pp(input logic [3:0] a, output logic [7:0] y);\n"
                 "  assign y = {a, a};\n"
                 "  initial #2 $display(\"%h\", a);\n"
                 "endprogram\n"
                 "module t;\n"
                 "  logic [3:0] w4; logic [15:0] w16;\n"
                 "  J j(.a(8'hAB), .b(w4));\n"
                 "  pp p(.a(8'hCD), .y(w16));\n"
                 "  initial #1 $display(\"%h %h %h\", j.a, w4, w16);\n"
                 "endmodule\n",
                 f),
      "b b 00dd\nd\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     DISABLED_PatternConnectedToAnUnpackedArrayInputPort) {
  constexpr const char* kReadThroughTheInstance =
      "  initial #1 $display(\"%0d\", u.arr[1]);\n";
  for (const auto& [kDeclaration, kReader] :
       {std::pair{"module s(input var int arr[2]); endmodule\n",
                  kReadThroughTheInstance},
        std::pair{"interface s(input var int arr[2]); endinterface\n",
                  kReadThroughTheInstance},
        std::pair{"program s(input var int arr[2]);\n"
                  "  initial #1 $display(\"%0d\", arr[1]);\n"
                  "endprogram\n",
                  ""}}) {
    const std::string kSrc = std::string(kDeclaration) +
                             "module t;\n"
                             "  s u(.arr('{1, 2}));\n" +
                             kReader + "endmodule\n";
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), "2\n") << kSrc;
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
  }
}

constexpr const char* kArrayFormals =
    "typedef int a_t [2];\n"
    "typedef int d_t [];\n"
    "typedef int q_t [$];\n"
    "module t;\n"
    "  int q [$][2];\n"
    "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
    "  int b [4] = '{5, 6, 7, 8};\n"
    "  int s [2] = '{3, 4};\n"
    "  int s2 [2:1] = '{3, 4};\n"
    "  int r;\n"
    "  function automatic a_t f(); return '{8, 9}; endfunction\n"
    "  function automatic int fx(int a [2]);\n"
    "    return a[0] * 10 + a[1];\n"
    "  endfunction\n"
    "  function automatic int fd(int a []);\n"
    "    return a.size() * 100 + a[0] * 10 + a[1];\n"
    "  endfunction\n"
    "  function automatic int fq(int a [$]);\n"
    "    return a.size() * 100 + a[0] * 10 + a[1];\n"
    "  endfunction\n"
    "  task automatic tx(input int a [2], output int o);\n"
    "    o = a[0] * 10 + a[1];\n"
    "  endtask\n"
    "  function automatic int ft(a_t a); return a[0] * 10 + a[1]; endfunction\n"
    "  function automatic int gd(d_t a);\n"
    "    return a.size() * 100 + a[0] * 10 + a[1];\n"
    "  endfunction\n"
    "  function automatic int gq(q_t a);\n"
    "    return a.size() * 100 + a[0] * 10 + a[1];\n"
    "  endfunction\n";

std::string WithArrayFormals(const std::string& body) {
  return std::string(kArrayFormals) + "  initial begin\n" + body +
         "  end\nendmodule\n";
}

TEST(AssignmentLikeContextSim, AnUntypedPatternTakesTheShapeOfAnArrayFormal) {
  SimFixture f;
  EXPECT_EQ(RunCapture(WithArrayFormals("    $display(\"%0d %0d %0d\", "
                                        "fq('{4, 5, 6}), fd('{4, 5, 6}), "
                                        "fx('{4, 5}));\n"),
                       f),
            "345 345 45\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim, ACallResultArrayIsCopiedIntoAnArrayFormal) {
  SimFixture f;
  EXPECT_EQ(RunCapture(WithArrayFormals("    tx(f(), r);\n"
                                        "    $display(\"%0d %0d %0d %0d\", "
                                        "fx(f()), fd(f()), fq(f()), r);\n"),
                       f),
            "89 289 289 89\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim, APoppedArrayIsCopiedIntoAFixedFormal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(WithArrayFormals(
                     "    q = '{'{1, 2}, '{3, 4}, '{5, 6}, '{7, 8}};\n"
                     "    r = fx(q.pop_front());\n"
                     "    $display(\"%0d %0d %0d\", r, q.size(), fx(q[0]));\n"),
                 f),
      "12 3 34\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim, ASubarrayIsCopiedIntoAnArrayFormal) {
  SimFixture f;
  EXPECT_EQ(RunCapture(WithArrayFormals("    $display(\"%0d %0d %0d\", "
                                        "fx(m[1]), fd(m[1]), fq(m[0]));\n"),
                       f),
            "34 234 212\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim, ASliceIsCopiedIntoAnArrayFormal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(WithArrayFormals("    $display(\"%0d %0d %0d\", "
                                  "fx(b[1:2]), fd(b[2:3]), fq(b[0:1]));\n"),
                 f),
      "67 278 256\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     AnElementOfAQueueOfArraysIsCopiedIntoAnArrayFormal) {
  SimFixture f;
  EXPECT_EQ(RunCapture(WithArrayFormals(
                           "    q = '{'{1, 2}, '{3, 4}, '{5, 6}, '{7, 8}};\n"
                           "    $display(\"%0d %0d %0d\", "
                           "fx(q[2]), fd(q[1]), fq(q[3]));\n"),
                       f),
            "56 234 278\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     AnUnpackedArrayConcatenationIsCopiedIntoAnArrayFormal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(WithArrayFormals(
                     "    $display(\"%0d %0d %0d %0d\", "
                     "fx({1, 2}), fd({3, 4}), fq({5, 6}), fd({s, 7}));\n"),
                 f),
      "12 234 256 334\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     AConcatenationForAnIntegralFormalRefusesAnUnsizedConstant) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  function automatic int fs(int a); return a; endfunction\n"
      "  function automatic int fx(int a [2]); return a[1]; endfunction\n"
      "  initial begin\n"
      "    $display(\"%0d\", fx({1, 2}));\n"
      "    $display(\"%0d\", fs({1, 2}));\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectNoErrorOn(f.diag.Diagnostics(), {5});
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unsized constant is not allowed in a "
                            "concatenation",
                            6, "11.4.12"));
}

TEST(AssignmentLikeContextSim, AFixedArrayIsResizedIntoAVariableSizeFormal) {
  SimFixture f;
  EXPECT_EQ(RunCapture(WithArrayFormals("    $display(\"%0d %0d %0d\", "
                                        "fd(s), fq(s), fd(s2));\n"),
                       f),
            "234 234 234\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     AFixedFormalRefusesACallResultOfAnotherElementCount) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef int d_t [];\n"
          "module t;\n"
          "  function automatic d_t g2(); return '{1, 2}; endfunction\n"
          "  function automatic d_t g3(); return '{1, 2, 3}; endfunction\n"
          "  function automatic int fx(int a [2]);\n"
          "    return a[0] * 10 + a[1];\n"
          "  endfunction\n"
          "  int r2, r3;\n"
          "  initial begin\n"
          "    r2 = fx(g2());\n"
          "    r3 = fx(g3());\n"
          "    $display(\"%0d\", r2);\n"
          "  end\n"
          "endmodule\n",
          f),
      "12\n");
  ExpectNoErrorOn(f.diag.Diagnostics(), {10});
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array size mismatch: formal expects 2 elements, "
                            "actual has 3",
                            11, "7.7"));
}

TEST(AssignmentLikeContextSim,
     ATwoDimensionalFixedFormalRefusesACallResultOfAnotherRowCount) {
  SimFixture f;
  RunCapture(
      "typedef int r_t [][3];\n"
      "module t;\n"
      "  function automatic r_t g(); return '{'{1, 2, 3}, '{4, 5, 6}, "
      "'{7, 8, 9}}; endfunction\n"
      "  function automatic int s2(int a [2][3]); return a[1][2]; endfunction\n"
      "  int r;\n"
      "  initial r = s2(g());\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array size mismatch: formal expects 2 elements "
                            "in dimension 1, actual has 3",
                            6, "7.7"));
}

TEST(AssignmentLikeContextSim,
     AnAssociativeCallResultIsCopiedIntoAnAssociativeFormal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef int aa_t [string];\n"
                       "module t;\n"
                       "  function automatic aa_t ga();\n"
                       "    aa_t x; x[\"k\"] = 7; x[\"j\"] = 1; return x;\n"
                       "  endfunction\n"
                       "  function automatic int fa(int a [string]);\n"
                       "    return a.num() * 10 + a[\"k\"];\n"
                       "  endfunction\n"
                       "  initial $display(\"%0d\", fa(ga()));\n"
                       "endmodule\n",
                       f),
            "27\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim, AFormalNamedThroughATypedefTakesEachActual) {
  SimFixture f;
  EXPECT_EQ(RunCapture(WithArrayFormals(
                           "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", "
                           "ft(f()), ft('{4, 5}), ft(s), gd('{7, 8}), "
                           "gq('{7, 8, 9}), gd(f()), gq(s));\n"),
                       f),
            "89 45 34 278 378 289 234\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     ATwoDimensionalFormalTakesEachActualAndRunsACallOnce) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef int m_t [2][3];\n"
          "module t;\n"
          "  int r0 [3] = '{1, 2, 3};\n"
          "  int r1 [3] = '{4, 5, 6};\n"
          "  int calls;\n"
          "  function automatic m_t gm();\n"
          "    calls++; return '{'{1, 2, 3}, '{4, 5, 6}};\n"
          "  endfunction\n"
          "  function automatic int s2(int a [2][3]);\n"
          "    return a[0][0] + a[0][2] * 10 + a[1][1] * 100 + a[1][2] * "
          "1000;\n"
          "  endfunction\n"
          "  function automatic int fdm(int a [][3]);\n"
          "    return a.size() * 10000 + a[0][2] * 10 + a[1][1] * 100;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d %0d %0d\", "
          "s2('{'{1, 2, 3}, '{4, 5, 6}}), s2(gm()), s2('{default: 1}), "
          "s2('{2{'{1, 2, 3}}}), s2({r0, r1}));\n"
          "    $display(\"%0d %0d %0d %0d\", "
          "fdm('{'{1, 2, 3}, '{4, 5, 6}}), fdm(gm()), fdm({r0, r1}), calls);\n"
          "  end\n"
          "endmodule\n",
          f),
      "6531 6531 1111 3231 6531\n20530 20530 20530 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim, AStructArrayFormalTakesANestedPattern) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct { int x; int y; } st_t;\n"
          "typedef st_t sa_t [2];\n"
          "module t;\n"
          "  function automatic sa_t g(); return '{'{1, 2}, '{3, 4}}; "
          "endfunction\n"
          "  function automatic int fs(sa_t a);\n"
          "    return a[0].x + a[0].y * 10 + a[1].x * 100 + a[1].y * 1000;\n"
          "  endfunction\n"
          "  function automatic int fw(st_t a [2]);\n"
          "    return a[0].x + a[0].y * 10 + a[1].x * 100 + a[1].y * 1000;\n"
          "  endfunction\n"
          "  function automatic int fsd(st_t a []);\n"
          "    return a.size() * 10000 + a[0].x + a[0].y * 10 + a[1].x * 100 "
          "+\n"
          "           a[1].y * 1000;\n"
          "  endfunction\n"
          "  initial $display(\"%0d %0d %0d %0d %0d\", "
          "fs('{'{1, 2}, '{3, 4}}), fw('{'{1, 2}, '{3, 4}}), "
          "fsd('{'{1, 2}, '{3, 4}}), fs(g()), fsd(g()));\n"
          "endmodule\n",
          f),
      "4321 4321 24321 4321 24321\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     AConcatenationReachesTheArrayFormalOfAPackageAClassOrTheUnit) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk;\n"
                 "  function automatic int pfx(int a [2]);\n"
                 "    return a[0] * 10 + a[1];\n"
                 "  endfunction\n"
                 "endpackage\n"
                 "class C;\n"
                 "  function int mfx(int a [2]); return a[0] * 10 + a[1]; "
                 "endfunction\n"
                 "  static function int sfx(int a [2]);\n"
                 "    return a[0] * 10 + a[1];\n"
                 "  endfunction\n"
                 "endclass\n"
                 "function automatic int ufx(int a [2]);\n"
                 "  return a[0] * 10 + a[1];\n"
                 "endfunction\n"
                 "module t;\n"
                 "  C c = new;\n"
                 "  initial $display(\"%0d %0d %0d %0d\", pk::pfx({1, 2}), "
                 "c.mfx({3, 4}), C::sfx({5, 6}), ufx({7, 8}));\n"
                 "endmodule\n",
                 f),
      "12 34 56 78\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     AnArrayActualIsCopiedBackFromAnOutputOrInoutFormal) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int s3 [3];\n"
          "  int s [2] = '{3, 4};\n"
          "  int b [4] = '{1, 2, 3, 4};\n"
          "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "  int q [$][2] = '{'{1, 2}, '{3, 4}};\n"
          "  task automatic od(output int a []); a = '{5, 6, 7}; endtask\n"
          "  task automatic iod(inout int a []);\n"
          "    $display(\"in %0d\", a.size()); a = '{a[1], a[0]};\n"
          "  endtask\n"
          "  task automatic tx(output int a [2]); a = '{6, 7}; endtask\n"
          "  task automatic ti(inout int a [2]);\n"
          "    a = '{a[1] + 10, a[0] + 10};\n"
          "  endtask\n"
          "  initial begin\n"
          "    od(s3); iod(s);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", s3[0], s3[1], s3[2], s[0], "
          "s[1]);\n"
          "    tx(b[1:2]); tx(m[1]); tx(q[0]);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", b[0], b[1], b[2], "
          "b[3], m[1][0], m[1][1], q[0][0], q[0][1]);\n"
          "    ti(b[0:1]); ti(m[0]);\n"
          "    $display(\"%0d %0d %0d %0d\", b[0], b[1], m[0][0], m[0][1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "in 2\n5 6 7 4 3\n1 6 7 4 6 7 6 7\n16 11 12 11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     AFormalShapedByAClassParameterTakesEachSpecializationsShape) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class V #(int N = 2, type T = int);\n"
          "  typedef T r_t [N];\n"
          "  function int f(r_t a);\n"
          "    return $bits(a[0]) * 100 + $size(a) * 10 + a[N-1];\n"
          "  endfunction\n"
          "  function int g(int a [N]); return $size(a) * 10 + a[N-1]; "
          "endfunction\n"
          "  function int h(int a [N-1:0]); return $size(a) * 10 + a[0]; "
          "endfunction\n"
          "  function r_t mk();\n"
          "    r_t r;\n"
          "    foreach (r[i]) r[i] = i + 1;\n"
          "    return r;\n"
          "  endfunction\n"
          "  function int viaf(); return f(mk()); endfunction\n"
          "endclass\n"
          "module t;\n"
          "  V #(3, byte) v3 = new;\n"
          "  V v2 = new;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d %0d\", v2.viaf(), v3.viaf(), v2.viaf(),\n"
          "             v3.f('{4, 5, 6}));\n"
          "    $display(\"%0d %0d %0d %0d\", v3.g('{4, 5, 6}), v3.h('{4, 5, "
          "6}),"
          "\n"
          "             v2.g('{4, 5}), v2.h('{4, 5}));\n"
          "  end\n"
          "endmodule\n",
          f),
      "3222 833 3222 836\n36 36 25 25\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContextSim,
     AnInoutVariableSizeFormalThatGrowsLeavesItsFixedActualAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int s [2] = '{3, 4};\n"
                       "  task automatic grow(inout int a []); a = '{1, 2, 3}; "
                       "endtask\n"
                       "  initial begin\n"
                       "    grow(s);\n"
                       "    $display(\"%0d %0d\", s[0], s[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 4\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array size mismatch in assignment to fixed-size "
                            "array",
                            5, "7.6"));
}

}  // namespace
