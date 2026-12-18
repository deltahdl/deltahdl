#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(ConcatenationSim, ConcatWithVariables) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a, b;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    a = 4'hC;\n"
      "    b = 4'h3;\n"
      "    result = {a, b};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xC3u);
}

TEST(ConcatenationSim, ConcatDoesNotInterfere) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial a = {4'h1, 4'h2};\n"
      "  initial b = 8'd99;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), 0x12u);
  EXPECT_EQ(vb->value.ToUint64(), 99u);
}

TEST(ConcatenationElaboration, ConcatenationInContAssign) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] x, y;\n"
      "  assign a = {x, y};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ConcatenationElaboration, ConstantConcatenationInParam) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter [15:0] P = {8'hAB, 8'hCD};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ConcatenationSim, ConcatInAlwaysComb) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] hi, lo;\n"
      "  logic [7:0] result;\n"
      "  initial begin\n"
      "    hi = 4'hA;\n"
      "    lo = 4'hB;\n"
      "  end\n"
      "  always_comb begin\n"
      "    result = {hi, lo};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
}

TEST(ConcatenationSim, LhsConcatUnpacking) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [3:0] a, b;\n"
      "  initial {a, b} = 8'hC3;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* va = f.ctx.FindVariable("a");
  auto* vb = f.ctx.FindVariable("b");
  ASSERT_NE(va, nullptr);
  ASSERT_NE(vb, nullptr);
  EXPECT_EQ(va->value.ToUint64(), 0xCu);
  EXPECT_EQ(vb->value.ToUint64(), 0x3u);
}

TEST(ConcatenationSim, ConcatThreeVariables) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a, b, c;\n"
      "  logic [11:0] result;\n"
      "  initial begin\n"
      "    a = 4'hA;\n"
      "    b = 4'hB;\n"
      "    c = 4'hC;\n"
      "    result = {a, b, c};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABCu);
}

TEST(ConcatenationSim, NestedConcatSim) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a, b, c;\n"
      "  logic [11:0] result;\n"
      "  initial begin\n"
      "    a = 4'h1;\n"
      "    b = 4'h2;\n"
      "    c = 4'h3;\n"
      "    result = {a, {b, c}};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x123u);
}

TEST(ConcatenationElaboration, UnsizedConstantInConcatRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] x;\n"
      "  initial a = {x, 1};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 4, "11.4.12"));
}

TEST(ConcatenationElaboration, SelectOnConcatLvalueRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [3:0] a, b;\n"
      "  initial {a, b}[2] = 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "select of a concatenation shall not be used as an lvalue",
                    3, "11.4.12"));
}

TEST(ConcatenationElaboration, UnsizedConstantInNestedConcatRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [11:0] a;\n"
      "  logic [3:0] x;\n"
      "  initial a = {x, {x, 7}};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 4, "11.4.12"));
}

TEST(ConcatenationElaboration, PartSelectOnConcatLvalueRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [3:0] a, b;\n"
      "  initial {a, b}[3:0] = 4'b0;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "select of a concatenation shall not be used as an lvalue",
                    3, "11.4.12"));
}

TEST(ConcatenationElaboration, SelectOnConcatNetLvalueRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire [3:0] a, b;\n"
      "  assign {a, b}[2] = 1'b1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "select of a concatenation shall not be used as an lvalue",
                    3, "11.4.12"));
}

TEST(ConcatenationSim, ConcatMixedWidths) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] b;\n"
      "  logic [11:0] result;\n"
      "  initial begin\n"
      "    a = 8'hAB;\n"
      "    b = 4'hC;\n"
      "    result = {a, b};\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABCu);
}

TEST(ConcatenationElaboration, UnsizedConstantInConcatInAForkArmNames11_4_12) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] x;\n"
      "  initial begin\n"
      "    fork\n"
      "      a = {x, 1};\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 6, "11.4.12"));
}

TEST(ConcatenationElaboration,
     UnsizedConstantInConcatInAnAssertionPassStatementNames11_4_12) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] x;\n"
      "  logic ok;\n"
      "  initial assert (ok) a = {x, 1};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 5, "11.4.12"));
}

TEST(ConcatenationElaboration,
     UnsizedConstantInConcatInAnAssertionFailStatementNames11_4_12) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] x;\n"
      "  logic ok;\n"
      "  initial assert (ok) else a = {x, 1};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 5, "11.4.12"));
}

TEST(ConcatenationElaboration,
     UnsizedConstantInConcatInARandcaseItemNames11_4_12) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] x;\n"
      "  initial randcase 1: a = {x, 1}; endcase\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 4, "11.4.12"));
}

TEST(ConcatenationElaboration,
     UnsizedConstantInConcatInARandsequenceCodeBlockNames11_4_12) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] x;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { a = {x, 1}; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 6, "11.4.12"));
}

TEST(ConcatenationElaboration,
     UnsizedConstantInConcatInAForLoopInitializationNames11_4_12) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] x;\n"
      "  int i;\n"
      "  initial for (a = {x, 1}; i < 1; i = i + 1) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 5, "11.4.12"));
}

TEST(ConcatenationElaboration,
     UnsizedConstantInConcatInAForLoopStepNames11_4_12) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [7:0] a;\n"
      "  logic [3:0] x;\n"
      "  int i;\n"
      "  initial for (i = 0; i < 1; a = {x, 1}) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 5, "11.4.12"));
}

TEST(ConcatenationElaboration, UnsizedInBlockScalarDeclInitError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  initial begin\n"
      "    static int x = {1, 2};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unsized constant is not allowed in a concatenation", 3, "11.4.12"));
}

TEST(ConcatenationElaboration, UnsizedInBlockArrayDeclInitAllowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  initial begin\n"
      "    static int q[$] = {1, 2};\n"
      "    static int a[2] = {3, 4};\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ConcatenationElaboration, MemberOfBitConcatenationIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int x, y, n;\n"
      "  bit b;\n"
      "  initial n = {x, y}.run();\n"
      "  initial b = {3{x}}.m;\n"
      "  initial n = {x, 8'h1, \"ab\"}.run();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'run' is no member or built-in method of the "
                            "integral value a concatenation yields",
                            4, "11.4.12"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'m' is no member or built-in method of the "
                            "integral value a concatenation yields",
                            5, "11.4.12"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'run' is no member or built-in method of the "
                            "integral value a concatenation yields",
                            6, "11.4.12"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(ConcatenationElaboration, UnsizedConstantInReplicationReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  logic [31:0] y;\n"
      "  initial y = {4{1}};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unsized constant is not allowed in a "
                            "concatenation",
                            3, "11.4.12"));
}

TEST(ConcatenationElaboration, ConcatenationRulesHeldInSubroutines) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  logic [3:0] a, b;\n"
      "  typedef int q_t [$];\n"
      "  function automatic logic [7:0] f(logic [3:0] x);\n"
      "    return {x, 1};\n"
      "  endfunction\n"
      "  function automatic q_t g();\n"
      "    return {1, 2};\n"
      "  endfunction\n"
      "  task automatic h();\n"
      "    {2{a}} = 8'h0;\n"
      "    {a, b}[0] = 1'b1;\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unsized constant is not allowed in a "
                            "concatenation",
                            5, "11.4.12"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an assignment target cannot contain a "
                            "replication",
                            11, "11.4.12.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(ConcatenationElaboration,
     SelectOnConcatAssignedWithinAnExpressionRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [3:0] a, b, x;\n"
      "  initial begin\n"
      "    ++{a, b}[0];\n"
      "    x = ({a, b}[0] = 1'b1);\n"
      "    x = ({a, b}[1] += 1'b1);\n"
      "    {a, b}[2] += 1'b1;\n"
      "    x = {a, b}[3:0];\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {4u, 5u, 6u, 7u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "select of a concatenation shall not be used as an lvalue", line,
        "11.4.12"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

void ExpectUnsizedReportedOnlyWhereMarked(const std::string& src) {
  ElabFixture f;
  ElaborateSrc(src, f);
  const std::vector<uint32_t> kReported = LinesHolding(src, "4'h1, 9}");
  for (uint32_t line : kReported) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "unsized constant is not allowed in a concatenation", line, "11.4.12"))
        << line;
  }
  EXPECT_EQ(std::size_t{f.diag.ErrorCount()}, kReported.size())
      << ErrorsOf(f.diag.Diagnostics()) << src;
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedInInstantiatedGenerateBlocks) {
  ExpectUnsizedReportedOnlyWhereMarked(
      "module t #(parameter int P = 1);\n"
      "  int mk [2];\n"
      "  if (P == 1) begin : gi\n"
      "    logic [7:0] a = {4'h1, 9};\n"
      "    logic [7:0] b;\n"
      "    wire [7:0] w;\n"
      "    int q [$][2];\n"
      "    int k [2];\n"
      "    assign w = {4'h1, 9};\n"
      "    initial begin\n"
      "      b = {4'h1, 9};\n"
      "      q.push_back({1, 2});\n"
      "      k = {1, 2};\n"
      "      mk = {1, 2};\n"
      "    end\n"
      "  end\n"
      "  if (P == 0) begin : gz\n"
      "  end else begin : ge\n"
      "    logic [7:0] y = {4'h1, 9};\n"
      "  end\n"
      "  case (P)\n"
      "    1: begin : gc\n"
      "      logic [7:0] c = {4'h1, 9};\n"
      "    end\n"
      "  endcase\n"
      "  for (genvar i = 0; i < 2; i++) begin : gl\n"
      "    logic [7:0] d;\n"
      "    initial d = {4'h1, 9};\n"
      "    if (i == 0) begin : gn\n"
      "      typedef int pair_t [2];\n"
      "      typedef logic [7:0] octet_t;\n"
      "      pair_t e;\n"
      "      logic [7:0] x = {4'h1, 9};\n"
      "      initial e = {1, 2};\n"
      "    end\n"
      "  end\n"
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedConstantReportedInClassMembers) {
  ExpectUnsizedReportedOnlyWhereMarked(
      "package pk;\n"
      "  class PC;\n"
      "    parameter logic [7:0] CD = {4'h1, 9};\n"
      "    logic [7:0] pa = {4'h1, 9};\n"
      "    int pb [2] = {1, 2};\n"
      "    int pq [$][2];\n"
      "    static int spq [$][2];\n"
      "    function void f();\n"
      "      logic [7:0] x;\n"
      "      x = {4'h1, 9};\n"
      "      PC::spq.push_back({1, 2});\n"
      "      this.pq.push_back({1, 2});\n"
      "      pb = {1, 2};\n"
      "      this.pb = {1, 2};\n"
      "    endfunction\n"
      "  endclass\n"
      "endpackage\n"
      "class CP #(parameter logic [7:0] CB = {4'h1, 9});\n"
      "endclass\n"
      "class UC;\n"
      "  typedef int two_t [2];\n"
      "  two_t ut2 = {1, 2};\n"
      "  int uq [$][2];\n"
      "  int ua [2];\n"
      "  function void fu(int fa [2]);\n"
      "  endfunction\n"
      "  extern function void g();\n"
      "  class N;\n"
      "    logic [7:0] na = {4'h1, 9};\n"
      "    int nb [2] = {1, 2};\n"
      "    task tk();\n"
      "      nb = {1, 2};\n"
      "      na = {4'h1, 9};\n"
      "    endtask\n"
      "  endclass\n"
      "endclass\n"
      "function void UC::g();\n"
      "  ua = {1, 2};\n"
      "  uq.push_back({1, 2});\n"
      "  ua[0:1] = {1, 2};\n"
      "  ua[0] = {4'h1, 9};\n"
      "endfunction\n"
      "class UD extends UC;\n"
      "  UC keep;\n"
      "  function void h();\n"
      "    UC other;\n"
      "    other.fu({1, 2});\n"
      "    keep.fu({1, 2});\n"
      "    super.fu({1, 2});\n"
      "    super.uq.push_back({1, 2});\n"
      "    this.keep.uq.push_back({1, 2});\n"
      "    keep.uq.push_back({1, 2});\n"
      "    uq.push_back({1, 2});\n"
      "    super.ua = {1, 2};\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  class MC;\n"
      "    function void f(int fa [2]);\n"
      "      fa = {1, 2};\n"
      "    endfunction\n"
      "    function void g();\n"
      "      MC peer;\n"
      "      f({1, 2});\n"
      "      this.f({1, 2});\n"
      "      peer.f({1, 2});\n"
      "    endfunction\n"
      "  endclass\n"
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedConstantReportedInTheUnitAndPackages) {
  ExpectUnsizedReportedOnlyWhereMarked(
      "typedef int row_t [2];\n"
      "logic [7:0] u = {4'h1, 9};\n"
      "row_t ur = {1, 2};\n"
      "function automatic logic [7:0] uf();\n"
      "  int lq [$][2];\n"
      "  row_t lr;\n"
      "  lq.push_back({1, 2});\n"
      "  lr = {1, 2};\n"
      "  return {4'h1, 9};\n"
      "endfunction\n"
      "task automatic ut();\n"
      "  ur = {1, 2};\n"
      "  $unit::ur = {1, 2};\n"
      "  u = {4'h1, 9};\n"
      "endtask\n"
      "package p;\n"
      "  typedef int prow_t [2];\n"
      "  typedef struct { int a [2]; logic [7:0] b; } ps_t;\n"
      "  prow_t pr = {1, 2};\n"
      "  ps_t pv;\n"
      "  logic [7:0] pl = {4'h1, 9};\n"
      "  int pq [$][2];\n"
      "  function automatic void pf2(int a [2]);\n"
      "  endfunction\n"
      "  function automatic void pf();\n"
      "    int n;\n"
      "    n = pq.size();\n"
      "    pf2({1, 2});\n"
      "    pq.push_back({1, 2});\n"
      "    pv.a = {1, 2};\n"
      "    pv.b = {4'h1, 9};\n"
      "    pl = {4'h1, 9};\n"
      "  endfunction\n"
      "endpackage\n"
      "module t;\n"
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     UnpackedArrayTargetsFoundThroughTypedefsAndMemberChains) {
  ExpectUnsizedReportedOnlyWhereMarked(
      "interface I;\n"
      "  int iq [$][2];\n"
      "endinterface\n"
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  typedef logic [7:0] byte_t;\n"
      "  typedef struct { int a [2]; logic [7:0] b; } in_t;\n"
      "  typedef struct { in_t n; } out_t;\n"
      "  row_t r = {1, 2};\n"
      "  row_t s;\n"
      "  byte_t c = {4'h1, 9};\n"
      "  byte_t d;\n"
      "  out_t o;\n"
      "  initial begin\n"
      "    s = {1, 2};\n"
      "    d = {4'h1, 9};\n"
      "    o.n.a = {1, 2};\n"
      "    o.n.b = {4'h1, 9};\n"
      "    {c, d} = {8'h1, 8'h2};\n"
      "  end\n"
      "  task automatic tv(virtual I vi);\n"
      "    in_t li;\n"
      "    vi.iq.push_back({1, 2});\n"
      "    li.a = {1, 2};\n"
      "    li.b = {4'h1, 9};\n"
      "  endtask\n"
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnitNamesReachGenerateBlocksFromTheTop) {
  ExpectUnsizedReportedOnlyWhereMarked(
      "module t;\n"
      "  if (1) begin : g\n"
      "    int gq [$][2];\n"
      "  end\n"
      "  int tq [$][2];\n"
      "endmodule\n"
      "function automatic void uf();\n"
      "  logic [7:0] ul;\n"
      "  t.g.gq.push_back({1, 2});\n"
      "  t.tq.push_back({1, 2});\n"
      "  $root.t.g.gq.push_back({1, 2});\n"
      "  ul = {4'h1, 9};\n"
      "endfunction\n");
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedInStatementPartsAndSelects) {
  ExpectUnsizedReportedOnlyWhereMarked(
      "module t;\n"
      "  logic [7:0] x, y;\n"
      "  logic [15:0] w;\n"
      "  int q [$];\n"
      "  int r [$];\n"
      "  initial begin\n"
      "    case (x)\n"
      "      {4'h1, 9}: y = 1;\n"
      "      {4'h1, 4'h2}: y = 2;\n"
      "      default: y = 0;\n"
      "    endcase\n"
      "    #({4'h1, 9}) y = 3;\n"
      "    #({4'h1, 4'h2}) y = 3;\n"
      "    @({4'h1, 9}) y = 4;\n"
      "    @({x, y}) y = 4;\n"
      "    for (int i = 0; i < {4'h1, 9}; i++) y = 5;\n"
      "    for (int i = 0; i < {4'h1, 4'h2}; i++) y = 5;\n"
      "    repeat ({4'h1, 9}) y = 6;\n"
      "    repeat ({4'h1, 4'h2}) y = 6;\n"
      "    randcase\n"
      "      {4'h1, 9}: y = 7;\n"
      "      {4'h1, 4'h2}: y = 8;\n"
      "    endcase\n"
      "    y = w[{4'h1, 9}];\n"
      "    y = w[{2'h1, 2'h2}];\n"
      "    r = q.find with (item == {4'h1, 9});\n"
      "    r = q.find with (item == {4'h1, 4'h2});\n"
      "  end\n"
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedInDelaysTerminalsAndGenerateChoices) {
  ExpectUnsizedReportedOnlyWhereMarked(
      "module t;\n"
      "  wire a, b, o1, o2, o3, o4, o5, o6;\n"
      "  assign #({4'h1, 9}) o1 = a;\n"
      "  assign #({4'h1, 4'h2}) o2 = a;\n"
      "  wire #({4'h1, 9}) n1 = a;\n"
      "  wire #({4'h1, 4'h2}) n2 = a;\n"
      "  and #({4'h1, 9}) g1(o3, a, b);\n"
      "  and #({4'h1, 4'h2}) g2(o4, a, b);\n"
      "  and g3(o5, a, {4'h1, 9} != 0);\n"
      "  and g4(o6, a, {4'h1, 4'h2} != 0);\n"
      "  if ({4'h1, 9} == 0) begin : c1\n"
      "  end else if ({4'h1, 9} != 0) begin : c2\n"
      "  end\n"
      "  if ({4'h1, 4'h2} == 0) begin : c3\n"
      "  end\n"
      "  case ({4'h1, 9})\n"
      "    {4'h1, 9}: begin : c4\n"
      "    end\n"
      "    {4'h1, 4'h2}: begin : c5\n"
      "    end\n"
      "    default: begin : c6\n"
      "    end\n"
      "  endcase\n"
      "endmodule\n");
}

TEST(ConcatenationElaboration,
     UnsizedConstantReportedInDefparamsAndGenerateLoopSteps) {
  ExpectUnsizedReportedOnlyWhereMarked(
      "module m;\n"
      "  parameter logic [63:0] P = 0;\n"
      "  parameter logic [63:0] Q = 0;\n"
      "endmodule\n"
      "module t;\n"
      "  m u();\n"
      "  defparam u.P = {4'h1, 9};\n"
      "  defparam u.Q = {4'h1, 4'h2};\n"
      "  for (genvar i = 0; i < 2; i = i + {4'h1, 9}) begin : gl\n"
      "  end\n"
      "  for (genvar j = 0; j < 2; j = j + {4'h0, 4'h1}) begin : gm\n"
      "  end\n"
      "endmodule\n");
}

TEST(ConcatenationElaboration, UnsizedConstantReportedInArgumentDefaults) {
  ExpectUnsizedReportedOnlyWhereMarked(
      "package p;\n"
      "  function automatic int pf(int a = {4'h1, 9});\n"
      "    return a;\n"
      "  endfunction\n"
      "  function automatic int pg(int a = {4'h1, 4'h2});\n"
      "    return a;\n"
      "  endfunction\n"
      "endpackage\n"
      "class C;\n"
      "  task ct(int a = {4'h1, 9});\n"
      "  endtask\n"
      "  task cu(int a = {4'h1, 4'h2});\n"
      "  endtask\n"
      "endclass\n"
      "module t;\n"
      "  function automatic int f(int a = {4'h1, 9});\n"
      "    return a;\n"
      "  endfunction\n"
      "  function automatic int g(int a = {4'h1, 4'h2});\n"
      "    return a;\n"
      "  endfunction\n"
      "endmodule\n");
}

}  // namespace
