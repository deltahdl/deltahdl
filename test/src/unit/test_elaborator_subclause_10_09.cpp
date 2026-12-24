#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "fixture_simulator.h"
#include "helpers_generate_block_items.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(AssignmentPatternElaboration, ReplicationPatternElaborates) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [3:0][7:0] x;\n"
      "  initial begin\n"
      "    x = '{4{8'hAB}};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternElaboration, IntegerAtomTypePatternElaborates) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int x;\n"
      "  initial begin\n"
      "    x = int'{42};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternElaboration, ConstantAssignmentPatternElaborates) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  localparam int arr [3] = '{10, 20, 30};\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd0;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternElaboration, TypeReferencePatternElaborates) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [1:0][7:0] x;\n"
      "  initial x = type(x)'{8'd1, 8'd2};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternElaboration, LhsPositionalPatternElaborates) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b; logic [1:0][7:0] v;\n"
      "  initial '{a, b} = v;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternElaboration, TypedPatternExpressionInPortIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module sub(input var int a);\n"
      "endmodule\n"
      "module top;\n"
      "  sub u(.a(int'{42}));\n"
      "endmodule\n",
      f);
  EXPECT_EQ(FindDiag(f, "an assignment pattern cannot be connected"), nullptr);
}

TEST(AssignmentPatternElaboration, ErrorLhsNamedKeys) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  logic [7:0] x, y;\n"
      "  initial '{a: x, b: y} = p;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 5, "10.9"));
}

TEST(AssignmentPatternElaboration, ErrorNonConstantInConstantPattern) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int x;\n"
      "  localparam int arr [3] = '{x, 2, 3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "localparam 'arr' initializer is not a constant expression",
                    3, "6.20.4"));
}

TEST(AssignmentPatternElaboration, ConstantPatternWithParameterMembers) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter int A = 10;\n"
      "  parameter int B = 20;\n"
      "  localparam int arr [2] = '{A, B};\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd0;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternElaboration, ConstantPatternWithLocalparamMembers) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  localparam int A = 5;\n"
      "  localparam int arr [2] = '{A, A};\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd0;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternElaboration, ExpressionUsableOutsideAssignmentSide) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int x;\n"
      "  initial x = int'{40} + 2;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentPatternElaboration, ErrorTypedLhsPatternNamedKeys) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  logic [7:0] x, y;\n"
      "  initial pair_t'{a: x, b: y} = p;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 5, "10.9"));
}

TEST(AssignmentPatternElaboration, ErrorLhsPatternBitCountMismatch) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  initial '{a, b} = 32'hDEADBEEF;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 3,
      "10.9"));
}

TEST(AssignmentPatternElaboration, AKeyedLhsPatternInsideForkIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, y;\n"
      "  logic [15:0] p;\n"
      "  initial fork\n"
      "    '{0: x, 1: y} = p;\n"
      "  join\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 5, "10.9"));
}

TEST(AssignmentPatternElaboration,
     AKeyedLhsPatternInAForInitializerIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, y;\n"
      "  logic [15:0] p;\n"
      "  integer i;\n"
      "  initial for ('{0: x, 1: y} = p; i < 2; i = i + 1) begin end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 5, "10.9"));
}

TEST(AssignmentPatternElaboration, AKeyedLhsPatternInAForStepIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, y;\n"
      "  logic [15:0] p;\n"
      "  integer i;\n"
      "  initial for (i = 0; i < 2; '{0: x, 1: y} = p) begin end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 5, "10.9"));
}

TEST(AssignmentPatternElaboration,
     AKeyedLhsPatternInAnAssertionPassStatementIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, y;\n"
      "  logic [15:0] p;\n"
      "  logic ok;\n"
      "  initial assert (ok) '{0: x, 1: y} = p;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 5, "10.9"));
}

TEST(AssignmentPatternElaboration,
     AKeyedLhsPatternInAnAssertionFailStatementIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, y;\n"
      "  logic [15:0] p;\n"
      "  logic ok;\n"
      "  initial assert (ok) else '{0: x, 1: y} = p;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 5, "10.9"));
}

TEST(AssignmentPatternElaboration, AKeyedLhsPatternInARandcaseItemIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, y;\n"
      "  logic [15:0] p;\n"
      "  initial randcase 1: '{0: x, 1: y} = p; endcase\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 4, "10.9"));
}

TEST(AssignmentPatternElaboration,
     AKeyedLhsPatternInARandsequenceCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, y;\n"
      "  logic [15:0] p;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { '{0: x, 1: y} = p; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 6, "10.9"));
}

TEST(AssignmentPatternElaboration,
     AKeyedLhsPatternInARandsequenceWeightCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x, y;\n"
      "  logic [15:0] p;\n"
      "  integer i;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : alt := 1 { '{0: x, 1: y} = p; };\n"
      "      alt : { i = 1; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 7, "10.9"));
}

TEST(AssignmentPatternElaboration, AMissizedLhsPatternInsideForkIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  initial fork\n"
      "    '{a, b} = 32'hDEADBEEF;\n"
      "  join\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 4,
      "10.9"));
}

TEST(AssignmentPatternElaboration,
     AMissizedLhsPatternInAForInitializerIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  integer i;\n"
      "  initial for ('{a, b} = 32'hDEADBEEF; i < 2; i = i + 1) begin end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 4,
      "10.9"));
}

TEST(AssignmentPatternElaboration, AMissizedLhsPatternInAForStepIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  integer i;\n"
      "  initial for (i = 0; i < 2; '{a, b} = 32'hDEADBEEF) begin end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 4,
      "10.9"));
}

TEST(AssignmentPatternElaboration,
     AMissizedLhsPatternInAnAssertionPassStatementIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  logic ok;\n"
      "  initial assert (ok) '{a, b} = 32'hDEADBEEF;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 4,
      "10.9"));
}

TEST(AssignmentPatternElaboration,
     AMissizedLhsPatternInAnAssertionFailStatementIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  logic ok;\n"
      "  initial assert (ok) else '{a, b} = 32'hDEADBEEF;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 4,
      "10.9"));
}

TEST(AssignmentPatternElaboration,
     AMissizedLhsPatternInARandcaseItemIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  initial randcase 1: '{a, b} = 32'hDEADBEEF; endcase\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 3,
      "10.9"));
}

TEST(AssignmentPatternElaboration,
     AMissizedLhsPatternInARandsequenceCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { '{a, b} = 32'hDEADBEEF; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 5,
      "10.9"));
}

TEST(AssignmentPatternElaboration,
     AMissizedLhsPatternInARandsequenceWeightCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  integer i;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : alt := 1 { '{a, b} = 32'hDEADBEEF; };\n"
      "      alt : { i = 1; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 6,
      "10.9"));
}

TEST(AssignmentPatternElaboration, LhsPatternRulesReachFunctionBodies) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  function void fn();\n"
      "    '{0: a, 1: b} = 16'h0;\n"
      "    '{a, b} = 32'h0;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 4, "10.9"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 5,
      "10.9"));
}

TEST(AssignmentPatternElaboration, KeyedLhsPatternInContAssignIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  assign '{0: a, 1: b} = 16'h0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern shall use positional notation only", 3, "10.9"));
}

TEST(AssignmentPatternElaboration, UntypedPatternOnBothSidesIsError) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct packed { logic [7:0] x, y; } xy_t;\n"
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  initial '{a, b} = '{8'd1, 8'd2};\n"
      "  initial xy_t'{a, b} = '{8'd1, 8'd2};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an assignment between two untyped assignment "
                            "patterns gives neither a type",
                            4, "10.9"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "an assignment between two untyped assignment "
                             "patterns gives neither a type",
                             5, "10.9"));
}

TEST(AssignmentPatternElaboration, LhsPatternBitCountAgainstNamedRhs) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b; logic [31:0] p; logic [3:0] mem [2];\n"
      "  function logic [23:0] g(); return 0; endfunction\n"
      "  initial begin\n"
      "    '{a, b} = p;\n"
      "    '{a, b} = p[23:0];\n"
      "    '{a, b} = g();\n"
      "    '{a, b} = p[15:0];\n"
      "    '{a, b} = mem[1];\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 32 bits", 5,
      "10.9"));
  for (uint32_t line : {6u, 7u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "LHS assignment pattern needs 16 bits but RHS supplies 24 bits", line,
        "10.9"));
  }
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "LHS assignment pattern item has 8 bits but an "
                            "element of the right side has 1 bits",
                            8, "10.9"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 4 bits", 9,
      "10.9"));
}

TEST(AssignmentPatternElaboration, LhsPatternBitCountAgainstAnUnpackedArray) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef byte U[3];\n"
      "  U A; byte a, b, c; byte sq [2][2]; byte q[$];\n"
      "  initial begin\n"
      "    U'{a, b, c} = A;\n"
      "    '{a, b} = A;\n"
      "    '{a, b, c} = sq;\n"
      "    '{a, b, c} = q;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 16 bits but RHS supplies 24 bits", 6,
      "10.9"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "LHS assignment pattern needs 24 bits but RHS supplies 32 bits", 7,
      "10.9"));
  for (uint32_t line : {5u, 8u}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                               "LHS assignment pattern needs", line, "10.9"));
  }
}

TEST(AssignmentPatternElaboration, TypedLhsPatternItemWidthMismatchIsError) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct packed { logic [3:0] x; logic [11:0] y; } pair_t;\n"
      "module m;\n"
      "  logic [11:0] y4; logic [3:0] x12;\n"
      "  initial pair_t'{y4, x12} = 16'h0;\n"
      "  initial pair_t'{x12, y4} = 16'h0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "LHS assignment pattern item has 12 bits but "
                            "member 'x' of its type has 4 bits",
                            4, "10.9"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "LHS assignment pattern item has", 5, "10.9"));
}

TEST(AssignmentPatternElaboration,
     UntypedPatternInNonAssignmentPositionIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, v; logic [15:0] c;\n"
      "  initial begin\n"
      "    if ('{1}) a = 1;\n"
      "    a = '{1} ? 8'd1 : 8'd2;\n"
      "    c = {'{8'd1}, a};\n"
      "    a = v['{0}];\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {4u, 5u, 6u, 7u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "assignment pattern without a type prefix "
                              "outside an assignment-like context",
                              line, "10.9"));
  }
}

TEST(AssignmentPatternElaboration, NestedKeyedPatternInATargetIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [3:0] a; logic [3:0] b; } pair_t;\n"
      "  typedef struct packed { pair_t l; pair_t r; } quad_t;\n"
      "  pair_t q, q2;\n"
      "  quad_t w;\n"
      "  logic [3:0] x, y, x2, y2;\n"
      "  initial begin\n"
      "    {pair_t'{a: x, b: y}, q} = w;\n"
      "    quad_t'{pair_t'{a: x, b: y}, q} = w;\n"
      "    {pair_t'{x, y}, q} = w;\n"
      "  end\n"
      "  assign {pair_t'{a: x2, b: y2}, q2} = w;\n"
      "endmodule\n",
      f);
  constexpr std::string_view kMessage =
      "LHS assignment pattern shall use positional notation only";
  for (uint32_t line : {8u, 9u, 12u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, line, "10.9"))
        << line;
  }
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kMessage, 10, "10.9"));
}

constexpr std::string_view kAssocPatternDecls =
    "  typedef int smap_t [string];\n"
    "  typedef int imap_t [int];\n"
    "  typedef int wmap_t [*];\n"
    "  smap_t s = smap_t'{\"a\": 1, default: 2};\n"
    "  imap_t i = imap_t'{3: 4};\n"
    "  wmap_t w = wmap_t'{8'h5: 6};\n"
    "  int n [int][string] = '{1: smap_t'{\"b\": 7},\n"
    "                          default: smap_t'{\"c\": 8}};\n";

TEST(AssignmentPatternElaboration, ATypedAssociativePatternIsNoCast) {
  const std::string kDecls(kAssocPatternDecls);
  const std::string kSources[] = {
      "module t;\n" + kDecls +
          "  initial begin\n"
          "    i = imap_t'{6: 1};\n"
          "    s = smap_t'{\"d\": i[6]};\n"
          "    w = wmap_t'{8'h7: 1};\n"
          "    n = '{2: smap_t'{\"f\": 1}, default: smap_t'{\"g\": 2}};\n"
          "  end\n"
          "endmodule\n",
      "package pk;\n" + kDecls +
          "endpackage\n"
          "module t;\n"
          "  pk::smap_t m = pk::smap_t'{\"e\": 3};\n"
          "  initial pk::i = pk::imap_t'{7: 2};\n"
          "endmodule\n",
      kDecls + "module t;\n  initial i = imap_t'{8: 3};\nendmodule\n",
  };
  for (const std::string& src : kSources) {
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_FALSE(f.has_errors) << src;
  }
  EXPECT_TRUE(
      AcceptedInsideGenerateBlocks({"", "typedef int imap_t [int]; imap_t im;",
                                    "initial im = imap_t'{1: 2};"}));
}

TEST(AssignmentPatternElaboration, ACastToAnAssociativeTypeIsStillReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef int imap_t [int];\n"
      "  byte b;\n"
      "  imap_t i = imap_t'(b);\n"
      "  imap_t j = imap_t'{1: b};\n"
      "  initial i = imap_t'(b);\n"
      "  initial j = imap_t'{2: b};\n"
      "endmodule\n",
      f);
  constexpr std::string_view kMessage =
      "associative array type 'imap_t' is illegal as a bit-stream cast "
      "destination";
  for (uint32_t line : {4u, 6u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, line, "6.24.3"))
        << line;
  }
  for (uint32_t line : {5u, 7u}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kMessage, line, "6.24.3"))
        << line;
  }
}

TEST(AssignmentPatternElaboration, LhsPatternInsideGenerateBlocksIsPositional) {
  EXPECT_TRUE(RejectedInsideGenerateBlocks(
      {"", "logic a, b;", "initial '{x: a, y: b} = 2'b0;"},
      "LHS assignment pattern shall use positional notation only", "10.9"));
  EXPECT_TRUE(RejectedInsideGenerateBlocks(
      {"", "wire a, b;", "assign '{x: a, y: b} = 2'b0;"},
      "LHS assignment pattern shall use positional notation only", "10.9"));
  EXPECT_TRUE(AcceptedInsideGenerateBlocks(
      {"", "logic a, b;", "initial '{a, b} = 2'b0;"}));
}

TEST(AssignmentPatternElaboration, LhsPatternBitCountAgainstANetAndLiterals) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a, b; wire [7:0] u; wire [31:0] w;\n"
      "  initial '{a, b} = w[23:0];\n"
      "  initial '{a, b} = 1ns;\n"
      "  initial '{a, b} = '1;\n"
      "endmodule\n",
      f);
  const char* const kNeeds = "LHS assignment pattern needs 16 bits but RHS ";
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags, std::string(kNeeds) + "supplies 24 bits", 3,
                            "10.9"));
  EXPECT_TRUE(ReportedError(diags, std::string(kNeeds) + "supplies 64 bits", 4,
                            "10.9"));
  EXPECT_TRUE(
      ReportedError(diags, std::string(kNeeds) + "supplies 1 bits", 5, "10.9"));
}

TEST(AssignmentPatternElaboration, LhsPatternTakesAnElementOfAPackedParameter) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  logic [7:0] a, b;\n"
             "  localparam logic [1:0][1:0][7:0] P = 0;\n"
             "  initial '{a, b} = P[1];\n"
             "endmodule\n"));
}

struct JudgedItem {
  std::string_view text;
  std::string report = {};
};

std::string Totals(int needs, int supplies) {
  return "LHS assignment pattern needs " + std::to_string(needs) +
         " bits but RHS supplies " + std::to_string(supplies) + " bits";
}

std::string Item(int bits, std::string_view taken, int held) {
  return "LHS assignment pattern item has " + std::to_string(bits) +
         " bits but " + std::string(taken) + " has " + std::to_string(held) +
         " bits";
}

constexpr std::string_view kElement = "an element of the right side";

void ExpectJudged(std::string_view decls,
                  std::initializer_list<JudgedItem> items) {
  std::string src = "module m;\n  logic [7:0] a, b;\n";
  src += decls;
  for (const JudgedItem& item : items) {
    src += "  ";
    src += item.text;
    src += '\n';
  }
  src += "endmodule\n";
  ElabFixture f;
  ElaborateSrc(src, f);
  const auto& diags = f.diag.Diagnostics();
  for (const JudgedItem& item : items) {
    const uint32_t kLine = LineHolding(src, item.text);
    if (item.report.empty()) {
      EXPECT_FALSE(ErrorOnLine(diags, kLine)) << item.text;
    } else {
      EXPECT_TRUE(ReportedError(diags, item.report, kLine, "10.9"))
          << item.text;
    }
  }
}

TEST(AssignmentPatternElaboration, LhsPatternAgainstCallsAndCasts) {
  ExpectJudged(
      "  typedef byte U [2]; typedef byte V [3]; typedef U W [2];\n"
      "  typedef shortint S [2]; U A;\n"
      "  function U two(); return A; endfunction\n"
      "  function V three(); V r; return r; endfunction\n"
      "  function W rows(); W r; return r; endfunction\n"
      "  function S shorts(); S r; return r; endfunction\n"
      "  function type(A) same(); return A; endfunction\n",
      {{"initial '{a, b} = two();"},
       {"initial '{a, b} = three();", Totals(16, 24)},
       {"initial '{a, b} = rows()[1];"},
       {"initial '{a, b} = shorts()[1];", Item(8, kElement, 1)},
       {"initial '{a, b} = same();"},
       {"initial '{a, b} = same()[1];", Totals(16, 8)},
       {"initial '{a, b} = U'{8, 2};"},
       {"initial '{a, b} = V'{8, 2, 3};", Totals(16, 24)},
       {"initial '{a, b} = U'(16'h0203);"}});
}

TEST(AssignmentPatternElaboration, LhsPatternAgainstSelects) {
  ExpectJudged(
      "  logic [2:0][1:0][7:0] v; wire [2:0][1:0][7:0] n;\n"
      "  logic [2:0][7:0] r; localparam logic [31:0] P = 5;\n"
      "  logic [3:0] mem [2]; logic [1:0][7:0] wide [2];\n"
      "  logic [15:0] flat [2]; typedef byte U [2]; U rows [2];\n",
      {{"initial '{a, b} = v[1];"},
       {"initial '{a, b} = n[1];"},
       {"initial '{a, b} = v[1][0];", Totals(16, 8)},
       {"initial '{a, b} = r[1:0];"},
       {"initial '{a, b} = r[2:0];", Totals(16, 24)},
       {"initial '{a, b} = r[1 +: 2];"},
       {"initial '{a, b} = P[15:0];", Item(8, kElement, 1)},
       {"initial '{a, b} = P[23:0];", Totals(16, 24)},
       {"initial '{a, b} = P[0 +: 16];", Item(8, kElement, 1)},
       {"initial '{a, b} = mem[1];", Totals(16, 4)},
       {"initial '{a, b} = wide[1];"},
       {"initial '{a, b} = flat[1];", Item(8, kElement, 1)},
       {"initial '{a, b} = rows[1];"},
       {"initial '{a, b} = rows[1][0];", Totals(16, 8)}});
}

TEST(AssignmentPatternElaboration, LhsPatternAgainstVectorsAndOperators) {
  ExpectJudged(
      "  int i; logic [15:0] k; logic [7:0] x, y; shortint s; logic c, d;\n"
      "  logic [15:0] w1, w2; wire [7:0] p, q;\n",
      {{"initial '{a, b} = 16'hABCD;", Item(8, kElement, 1)},
       {"initial '{a, b} = k;", Item(8, kElement, 1)},
       {"initial '{a, b} = s;", Item(8, kElement, 1)},
       {"initial '{w1, w2} = i;", Item(16, kElement, 1)},
       {"assign '{p, q} = k;", Item(8, kElement, 1)},
       {"initial '{a, b} <= k;", Item(8, kElement, 1)},
       {"initial '{c, d} = k[1:0];"},
       {"initial '{a, b} = i++;", Totals(16, 32)},
       {"initial '{a, b} = (x inside {y});", Totals(16, 1)},
       {"initial '{a, b} = {x, y};", Item(8, kElement, 1)},
       {"initial '{a, b} = x + y;", Totals(16, 8)}});
}

TEST(AssignmentPatternElaboration, LhsPatternAgainstAStructure) {
  ExpectJudged(
      "  typedef struct { byte x [2]; byte y; } s_t; s_t s;\n"
      "  typedef struct packed { logic [3:0] hi; logic [11:0] lo; } p_t;\n"
      "  p_t p; logic [3:0] n4; logic [11:0] n12; byte r0 [2];\n"
      "  typedef struct { byte q [$]; } q_t; q_t part;\n"
      "  typedef struct { q_t w; byte y; } w_t; w_t whole;\n",
      {{"initial '{a, b} = s;", Totals(16, 24)},
       {"initial '{a, b} = s.x;"},
       {"initial '{a, b} = s.y;", Totals(16, 8)},
       {"initial '{r0, b} = s;"},
       {"initial '{b, r0} = s;", Item(8, "member 'x' of the right side", 16)},
       {"initial '{n4, n12} = p;"},
       {"initial '{n12, n4} = p;",
        Item(12, "member 'hi' of the right side", 4)},
       {"initial s_t'{r0, b} = s;"},
       {"initial w_t'{part, a} = whole;"}});
}

TEST(AssignmentPatternElaboration, LhsPatternOfArraysSelectsAndPatterns) {
  ExpectJudged(
      "  byte r0 [2], r1 [2], m1 [2][2]; logic [3:0] n4; logic [11:0] n12;\n",
      {{"initial '{r0, r1} = m1;"},
       {"initial '{r1, m1[1]} = m1;"},
       {"initial '{r0, b} = m1;", Totals(24, 32)},
       {"initial '{m1[0][1], a} = m1[1];"},
       {"initial '{m1[0][1], b} = 8'h1;", Totals(16, 8)},
       {"initial '{n4, n12} = r0;", Item(4, kElement, 8)},
       {"initial '{'{a, b}, r1} = m1;"},
       {"initial '{'{n4, n12}, r1} = m1;", Item(4, kElement, 8)},
       {"initial '{'{b, a}, r1} = 16'h2;", Totals(32, 16)}});
}

TEST(AssignmentPatternElaboration, TypedLhsPatternAgainstItsOwnType) {
  constexpr std::string_view kOwn = "an element of its type";
  ExpectJudged(
      "  typedef struct { byte x [2]; byte y; } s_t; s_t s; byte r1 [2];\n"
      "  typedef byte U [2]; typedef logic [1:0][7:0] V; typedef U W [2];\n"
      "  typedef logic [15:0] F; logic [3:0] n4; logic [11:0] n12; W rows;\n"
      "  logic f [8];\n",
      {{"initial s_t'{a, r1} = s;", Item(8, "member 'x' of its type", 16)},
       {"initial U'{a, b} = r1;"},
       {"initial V'{a, b} = 16'hABCD;"},
       {"initial U'{n4, n12} = r1;", Item(4, kOwn, 8)},
       {"initial V'{n4, n12} = 16'hABCD;", Item(4, kOwn, 8)},
       {"initial F'{a, b} = 16'hABCD;", Item(8, kOwn, 1)},
       {"initial int'{a, b, r1} = 32'h0;", Item(8, kOwn, 1)},
       {"initial byte'{f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7]} = a;"},
       {"initial type(r1)'{a, b} = r1;"},
       {"initial type(r1)'{n4, n12} = r1;", Item(4, kOwn, 8)},
       {"initial V'{a, b} = 24'h0;", Totals(16, 24)},
       {"initial W'{U'{a, b}, r1} = rows;"},
       {"initial W'{U'{n12, n4}, r1} = rows;", Item(12, kOwn, 8)},
       {"initial {V'{a, b}, n4} = 20'h0;"},
       {"initial {V'{n4, n12}, a} = 24'h0;", Item(4, kOwn, 8)}});
}

TEST(AssignmentPatternElaboration, LhsPatternAgainstPartsSizedAtRunTime) {
  ExpectJudged(
      "  typedef byte U [2]; U q [$], d [], h [string], r; byte w [4];\n"
      "  logic [3:0] n4; logic [11:0] n12;\n",
      {{"initial '{a, b} = q[0];"},
       {"initial '{n4, n12} = q[0];", Item(4, kElement, 8)},
       {"initial '{a, b} = d[0];"},
       {"initial '{n4, n12} = d[0];", Item(4, kElement, 8)},
       {"initial '{a, b} = h[\"k\"];"},
       {"initial '{n4, n12} = h[\"k\"];", Item(4, kElement, 8)},
       {"initial '{a, b, n4} = q[0];", Totals(20, 16)},
       {"initial '{a, b} = w[1:2];"},
       {"initial '{n4, n12} = w[1 +: 2];", Item(4, kElement, 8)},
       {"initial '{r, w[0:1]} = q[0:1];"},
       {"initial '{r, a} = q[0:1];", Item(8, kElement, 16)}});
}

TEST(AssignmentPatternElaboration, LhsPatternAgainstEnumerationsAndMembers) {
  ExpectJudged(
      "  typedef enum logic [7:0] {X, Y} e_t; e_t e; logic [3:0] n4, m4;\n"
      "  typedef enum logic [7:0] {P, Q} [1:0] v_t; v_t v;\n"
      "  typedef struct { byte x; byte y; } two_t; two_t s;\n"
      "  typedef struct { byte q [$]; } q_t; q_t part, other, parts [2];\n",
      {{"initial '{n4, m4} = e;", Item(4, kElement, 1)},
       {"initial '{a, b} = v;"},
       {"initial '{n4, m4, a} = v;", Item(4, kElement, 8)},
       {"initial '{a, n4, m4} = s;",
        Item(4, "member 'y' of the right side", 8)},
       {"initial '{part, other} = parts;"}});
}

TEST(AssignmentPatternElaboration, APackagesTypeBeforeALhsPatternIsMeasured) {
  ElabFixture f;
  ElaborateSrc(
      "package pk;\n"
      "  typedef struct packed { logic [1:0] p; logic q; } s_t;\n"
      "endpackage\n"
      "module m;\n"
      "  wire [1:0] a, d; wire b, c; wire [2:0] w, x;\n"
      "  alias w = pk::s_t'{a, b};\n"
      "  alias x = pk::s_t'{c, d};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_FALSE(ErrorOnLine(diags, 6));
  EXPECT_TRUE(
      ReportedError(diags, Item(1, "member 'p' of its type", 2), 7, "10.9"));
}

TEST(AssignmentPatternElaboration, LhsPatternIsMeasuredByTheNamesOfItsBlock) {
  ExpectJudged(
      "  byte x; localparam W = 1; typedef byte T;\n"
      "  typedef logic [1:0][7:0] k_t; byte idx [k_t];\n",
      {{"function void f(k_t x); '{a, b} = x; endfunction"},
       {"task t(int x); '{a, b} = x; endtask", Totals(16, 32)},
       {"initial begin logic [1:0][7:0] x; '{a, b} = x; end"},
       {"initial begin int x; '{a, b} = x; end", Totals(16, 32)},
       {"initial fork logic [1:0][7:0] x; '{a, b} = x; join"},
       {"initial for (int x = 0; x < 2; x++) '{a, b} = x;", Totals(16, 32)},
       {"initial foreach (idx[x]) '{a, b} = x;"},
       {"initial begin typedef k_t T; T y; '{a, b} = y; end"},
       {"initial begin typedef byte D [2]; D y; '{a, b} = y; end"},
       {"initial begin T y; '{a, b} = y; end", Totals(16, 8)},
       {"initial '{a, b} = x;", Totals(16, 8)}});
}

TEST(AssignmentPatternElaboration, LhsPatternInABlockWithItsOwnConstants) {
  ExpectJudged(
      "  logic [3:0][7:0] v; localparam W = 1; localparam byte Q = 1;\n"
      "  typedef logic [1:0][7:0] k_t;\n",
      {{"initial begin localparam W = 2; '{a, b} = v[W-1:0]; end"},
       {"initial begin localparam W = 2; byte y [W]; '{a, b} = y; end"},
       {"initial begin localparam W = 8; logic [1:0][W-1:0] y; "
        "'{a, b} = y; end"},
       {"initial begin localparam W = 8; logic [W-1:0] y; "
        "'{y, a} = v[1:0]; end"},
       {"initial begin localparam Q = k_t'(16'h0102); '{a, b} = Q; end"},
       {"initial begin localparam k_t Q = 2; '{a, b} = Q; end"}});
}

TEST(AssignmentPatternElaboration, LhsPatternInsideGenerateBlocksIsMeasured) {
  EXPECT_TRUE(RejectedInsideGenerateBlocks(
      {"", "logic [3:0] a, b;", "initial '{a, b} = 16'h1234;"},
      "LHS assignment pattern needs 8 bits but RHS supplies 16 bits", "10.9"));
}

}  // namespace
