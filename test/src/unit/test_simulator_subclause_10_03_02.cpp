#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_designs_printing.h"
#include "helpers_operand_sweep.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/net.h"
#include "simulator/sim_context.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ContAssignStatementSim, NetDrivenByConstant) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  wire [7:0] a;\n"
      "  assign a = 8'hAB;\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
}

TEST(ContAssignStatementSim, MultipleContinuousAssignments) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial a = 8'd10;\n"
      "  assign b = a + 8'd1;\n"
      "  assign c = a + 8'd2;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 11u);
  EXPECT_EQ(f.ctx.FindVariable("c")->value.ToUint64(), 12u);
}

TEST(ContAssignStatementSim, ContinuousAssignChain) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b, c;\n"
      "  initial a = 8'd7;\n"
      "  assign b = a;\n"
      "  assign c = b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 7u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 7u);
  EXPECT_EQ(f.ctx.FindVariable("c")->value.ToUint64(), 7u);
}

TEST(ContAssignStatementSim, ReEvaluatesWhenOperandChanges) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  assign b = a;\n"
      "  initial begin\n"
      "    a = 8'd10;\n"
      "    #1;\n"
      "    a = 8'd42;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 42u);
}

TEST(ContAssignStatementSim, ContAssignOnVectorVariable) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] wide;\n"
      "  assign wide = 16'hCAFE;\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xCAFEu);
}

TEST(ContAssignStatementSim, ContAssignToConcatenationLhs) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [3:0] hi, lo;\n"
      "  assign {hi, lo} = 8'hAB;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("hi")->value.ToUint64(), 0xAu);
  EXPECT_EQ(f.ctx.FindVariable("lo")->value.ToUint64(), 0xBu);
}

TEST(ContAssignStatementSim, EachNameOfAConcatenationTargetTakesItsOwnBits) {
  ExpectInputSweep(
      "  logic [7:0] word;\n"
      "  logic [3:0] hi, lo;\n"
      "  wire [7:0] y = {lo, hi};\n"
      "  assign {hi, lo} = word;\n",
      "word", 256,
      [](uint64_t word) { return ((word & 0xFU) << 4U) | (word >> 4U); });
}

TEST(ContAssignStatementSim, ContAssignDrivesImplicitlyDeclaredNet) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  assign w = 1'b1;\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ContAssignStatementSim, SelectTargetRegistersADriverOnTheNet) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  wire [1:0] w;\n"
      "  assign w[0] = 1'b1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* w = f.ctx.FindNet("w");
  ASSERT_NE(w, nullptr);
  EXPECT_EQ(w->drivers.size(), 1u);
}

TEST(ContAssignStatementSim, SelectTargetDrivesOnlyTheBitsItNames) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  tri0 [7:0] w;\n"
      "  assign w[3:0] = 4'hF;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* w = f.ctx.FindNet("w");
  ASSERT_NE(w, nullptr);
  EXPECT_EQ(w->BitStrength(0).s1_hi, Strength::kStrong);
  EXPECT_EQ(w->BitStrength(0).s0_hi, Strength::kHighz);
  EXPECT_EQ(w->BitStrength(4).s0_hi, Strength::kPull);
  EXPECT_EQ(w->BitStrength(4).s1_hi, Strength::kHighz);
}

TEST(ContAssignStatementSim, OverlappingSelectTargetsResolveAgainstEachOther) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  wire [3:0] w;\n"
      "  assign w[2:0] = 3'b111;\n"
      "  assign w[3:1] = 3'b000;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* w = f.ctx.FindNet("w");
  ASSERT_NE(w, nullptr);
  EXPECT_EQ(w->drivers.size(), 2u);
  EXPECT_EQ(w->resolved->value.ToString(), "0xx1");
}

TEST(ContAssignStatementSim, SelectTargetRunningOffLowEndDrivesItsOwnHighBits) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  tri0 [7:0] a;\n"
      "  assign a[1 -: 4] = 4'b1101;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* a = f.ctx.FindNet("a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->resolved->value.ToUint64() & 0xFFu, 0x03u);
}

TEST(ContAssignStatementSim,
     SelectTargetRunningOffLowEndLeavesTheOtherBitsUndriven) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  wire [7:0] a;\n"
      "  assign a[1 -: 4] = 4'b1101;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* a = f.ctx.FindNet("a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->resolved->value.ToString(), "zzzzzz11");
}

TEST(ContAssignStatementSim,
     SelectTargetRunningOffHighEndStillTakesItsLowBits) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  tri0 [7:0] a;\n"
      "  assign a[9:6] = 4'b1101;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* a = f.ctx.FindNet("a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->resolved->value.ToUint64() & 0xFFu, 0x40u);
}

TEST(ContAssignStatementSim, SelectTargetRunningOffBothEndsLandsItsMiddleBits) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  tri0 [7:0] a;\n"
      "  assign a[9 -: 12] = 12'hABC;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* a = f.ctx.FindNet("a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->resolved->value.ToUint64() & 0xFFu, 0xAFu);
}

TEST(ContAssignStatementSim, ConcatTargetRegistersADriverOnEachNet) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  wire carry_out, carry_in;\n"
      "  wire [3:0] sum_out, ina, inb;\n"
      "  assign ina = 4'd9;\n"
      "  assign inb = 4'd8;\n"
      "  assign carry_in = 1'b1;\n"
      "  assign {carry_out, sum_out} = ina + inb + carry_in;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* carry_out = f.ctx.FindNet("carry_out");
  auto* sum_out = f.ctx.FindNet("sum_out");
  ASSERT_NE(carry_out, nullptr);
  ASSERT_NE(sum_out, nullptr);
  EXPECT_EQ(carry_out->drivers.size(), 1u);
  EXPECT_EQ(sum_out->drivers.size(), 1u);
  EXPECT_EQ(sum_out->resolved->value.ToUint64(), 2u);
}

TEST(ContAssignStatementSim, ConcatTargetLeavesTheRestOfANetToResolution) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  tri0 [3:0] a;\n"
      "  wire b;\n"
      "  assign {b, a[1:0]} = 3'b111;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* a = f.ctx.FindNet("a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->drivers.size(), 1u);
  EXPECT_EQ(a->resolved->value.ToString(), "0011");
}

TEST(ContAssignStatementSim, ConcatTargetNamingOneNetTwiceTakesTwoSlots) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  wire [3:0] a;\n"
      "  assign {a[3:2], a[1:0]} = 4'ha;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* a = f.ctx.FindNet("a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->drivers.size(), 2u);
  EXPECT_EQ(a->resolved->value.ToUint64(), 0xAu);
}

TEST(ContAssignStatementSim, ConcatTargetEvaluatesTheRhsAtTheWholeTargetWidth) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  wire carry_out, carry_in;\n"
      "  wire [3:0] sum_out, ina, inb;\n"
      "  assign ina = 4'd9;\n"
      "  assign inb = 4'd8;\n"
      "  assign carry_in = 1'b1;\n"
      "  assign {carry_out, sum_out} = ina + inb + carry_in;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* carry_out = f.ctx.FindVariable("carry_out");
  auto* sum_out = f.ctx.FindVariable("sum_out");
  ASSERT_NE(carry_out, nullptr);
  ASSERT_NE(sum_out, nullptr);
  EXPECT_EQ(carry_out->value.ToUint64(), 1u);
  EXPECT_EQ(sum_out->value.ToUint64(), 2u);
}

TEST(ContAssignStatementSim, NestedConcatTargetEvaluatesAtTheOutermostWidth) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  wire carry_out, carry_in;\n"
      "  wire [1:0] sum_hi, sum_lo;\n"
      "  wire [3:0] ina, inb;\n"
      "  assign ina = 4'd9;\n"
      "  assign inb = 4'd8;\n"
      "  assign carry_in = 1'b1;\n"
      "  assign {carry_out, {sum_hi, sum_lo}} = ina + inb + carry_in;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* carry_out = f.ctx.FindVariable("carry_out");
  auto* sum_hi = f.ctx.FindVariable("sum_hi");
  auto* sum_lo = f.ctx.FindVariable("sum_lo");
  ASSERT_NE(carry_out, nullptr);
  ASSERT_NE(sum_hi, nullptr);
  ASSERT_NE(sum_lo, nullptr);
  EXPECT_EQ(carry_out->value.ToUint64(), 1u);
  EXPECT_EQ(sum_hi->value.ToUint64(), 0u);
  EXPECT_EQ(sum_lo->value.ToUint64(), 2u);
}

TEST(ContAssignStatementSim, ConcatTargetSignExtendsASignedRhs) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  wire signed [3:0] a;\n"
      "  wire c;\n"
      "  wire [3:0] s;\n"
      "  assign a = -4'sd1;\n"
      "  assign {c, s} = a;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* c = f.ctx.FindVariable("c");
  auto* sv = f.ctx.FindVariable("s");
  ASSERT_NE(c, nullptr);
  ASSERT_NE(sv, nullptr);
  EXPECT_EQ(c->value.ToUint64(), 1u);
  EXPECT_EQ(sv->value.ToUint64(), 0xFu);
}

TEST(ContAssignStatementSim, ConcatTargetFollowsItsOperandsAfterTimeZero) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  wire carry_out;\n"
      "  wire [3:0] sum_out;\n"
      "  logic [3:0] ina, inb;\n"
      "  logic carry_in;\n"
      "  assign {carry_out, sum_out} = ina + inb + carry_in;\n"
      "  initial begin\n"
      "    ina = 4'd9; inb = 4'd8; carry_in = 1'b1;\n"
      "    #1 $display(\"%b %b\", carry_out, sum_out);\n"
      "    ina = 4'd1; inb = 4'd2; carry_in = 1'b0;\n"
      "    #1 $display(\"%b %b\", carry_out, sum_out);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 0010\n0 0011\n");
}

TEST(ContAssignSim, ReEvaluatedWhenAStaticClassPropertyItReadsChanges) {
  auto v = RunAndGet(
      "module t;\n"
      "  class C; static int s = 60; endclass\n"
      "  wire [31:0] w;\n"
      "  int result;\n"
      "  assign w = C::s + 1;\n"
      "  initial begin\n"
      "    #1 C::s = 61;\n"
      "    #1 result = w;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 62u);
}

TEST(ContAssignSim, ReEvaluatedWhenAPackageVariableItReadsChanges) {
  auto v = RunAndGet(
      "package p;\n"
      "  int g = 70;\n"
      "endpackage\n"
      "module t;\n"
      "  wire [31:0] w;\n"
      "  int result;\n"
      "  assign w = p::g + 1;\n"
      "  initial begin\n"
      "    #1 p::g = 5;\n"
      "    #1 result = w;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 6u);
}

TEST(ContAssignStatementSim, AnUnchangedRhsValueGivesTheTargetNoEvent) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a = 0, b = 0; int n = 0;\n"
                       "  wire w;\n"
                       "  assign w = a & b;\n"
                       "  always @(w) if ($time > 0) n++;\n"
                       "  initial begin\n"
                       "    #1 a = 1; #1 a = 0; #1 b = 1;\n"
                       "    #1 $display(\"%0d %b\", n, w);\n"
                       "    a = 1;\n"
                       "    #1 $display(\"%0d %b\", n, w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0\n1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ContAssignStatementSim, UnpackedArrayTargetFollowsItsArraySource) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int vb [2];\n"
                 "  int va [2];\n"
                 "  assign va = vb;\n"
                 "  int vc [3];\n"
                 "  assign vc = {vb, 7};\n"
                 "  int vm [2][2];\n"
                 "  assign vm = {vb, vb};\n"
                 "  logic [7:0] lb [2];\n"
                 "  wire [7:0] wn [2];\n"
                 "  assign wn = {8'd7, 8'd8};\n"
                 "  wire [7:0] wq [3];\n"
                 "  assign wq = {lb, 8'd9};\n"
                 "  initial begin\n"
                 "    vb[0] = 3; vb[1] = 4; lb[0] = 8'h11; lb[1] = 8'h22;\n"
                 "    #1 $display(\"%0d %0d %0d %0d %0d %0d %0d\", va[0], "
                 "va[1], vc[0], vc[1], vc[2], vm[1][0], vm[1][1]);\n"
                 "    $display(\"%h %h %h %h %h\", wn[0], wn[1], wq[0], "
                 "wq[1], wq[2]);\n"
                 "    vb[1] = 9; lb[1] = 8'h33;\n"
                 "    #1 $display(\"%0d %0d %0d %h\", va[1], vc[1], "
                 "vm[0][1], wq[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3 4 3 4 7 3 4\n07 08 11 22 09\n9 9 9 33\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ContAssignStatementSim, ReEvaluatedWhenAnElementAtAVariableIndexChanges) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int mem [4];\n"
                       "  int a;\n"
                       "  int y, z;\n"
                       "  assign y = mem[a];\n"
                       "  assign z = mem[2];\n"
                       "  initial begin\n"
                       "    a = 1; mem[1] = 5; mem[2] = 6;\n"
                       "    #1 $display(\"%0d %0d\", y, z);\n"
                       "    mem[1] = 7; mem[2] = 8;\n"
                       "    #1 $display(\"%0d %0d\", y, z);\n"
                       "    a = 2;\n"
                       "    #1 $display(\"%0d\", y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 6\n7 8\n8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ContAssignStatementSim, ReEvaluatedWhenTheObjectOfAMethodChanges) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef enum {A, B, C} e;\n"
          "  e v = A, x, y;\n"
          "  string s = \"ab\";\n"
          "  int q[$], d[], m[string];\n"
          "  int n, c, qs, ds, ms;\n"
          "  assign x = v.next();\n"
          "  assign y = v.next().next();\n"
          "  assign n = s.len();\n"
          "  assign c = s.getc(0);\n"
          "  assign qs = q.size();\n"
          "  assign ds = d.size();\n"
          "  assign ms = m.num();\n"
          "  initial begin\n"
          "    #1 $display(\"%s %s %0d %0d %0d %0d %0d\", x.name(), y.name(), "
          "n, c, qs, ds, ms);\n"
          "    v = B; s = \"cdef\"; q.push_back(7); d = new[3]; m[\"k\"] = 1;\n"
          "    #1 $display(\"%s %s %0d %0d %0d %0d %0d\", x.name(), y.name(), "
          "n, c, qs, ds, ms);\n"
          "  end\n"
          "endmodule\n",
          f),
      "B C 2 97 0 0 0\nC A 4 99 1 3 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ContAssignStatementSim, ReEvaluatedWhenAWithClausesOperandChanges) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int q[$] = '{1, 2};\n"
                       "  int k = 1, sum, bare;\n"
                       "  assign sum = q.sum(v) with (v * k);\n"
                       "  assign bare = q.sum with (item * k);\n"
                       "  initial begin\n"
                       "    #1 $display(\"%0d %0d\", sum, bare);\n"
                       "    k = 5;\n"
                       "    #1 $display(\"%0d %0d\", sum, bare);\n"
                       "    q.push_back(4);\n"
                       "    #1 $display(\"%0d %0d\", sum, bare);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 3\n15 15\n35 35\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ContAssignStatementSim,
     ReEvaluatedWhenAnotherObjectIsWrittenToAMethodsHandle) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class K;\n"
                 "    int held;\n"
                 "    int taken = 0;\n"
                 "    function new(int v); held = v; endfunction\n"
                 "    function int get(); return held; endfunction\n"
                 "    function int take(); taken++; return taken; endfunction\n"
                 "  endclass\n"
                 "  K h = new(1);\n"
                 "  K r = new(0);\n"
                 "  int x, first, second;\n"
                 "  assign x = h.get();\n"
                 "  assign first = r.take();\n"
                 "  assign second = r.take();\n"
                 "  initial begin\n"
                 "    #1 $display(\"%0d %0d\", x, first != second);\n"
                 "    h = new(5);\n"
                 "    #1 $display(\"%0d\", x);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1\n5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ContAssignStatementSim, ReEvaluatedWhenASignalNamedThroughASelectChanges) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  logic v = 0;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  localparam int P = 1;\n"
                       "  leaf u[2]();\n"
                       "  for (genvar i = 0; i < 2; i++) begin : s\n"
                       "    logic v = 0;\n"
                       "  end\n"
                       "  for (genvar i = 0; i < 2; i++) begin : g\n"
                       "    wire w;\n"
                       "    assign w = s[1 - i].v;\n"
                       "  end\n"
                       "  wire a, b, c;\n"
                       "  assign a = u[0].v;\n"
                       "  assign b = u[P].v;\n"
                       "  assign c = s[0].v;\n"
                       "  initial begin\n"
                       "    #1 $display(\"%b\", {a, b, c, g[0].w, g[1].w});\n"
                       "    u[0].v = 1; s[0].v = 1;\n"
                       "    #1 $display(\"%b\", {a, b, c, g[0].w, g[1].w});\n"
                       "    u[1].v = 1; s[1].v = 1;\n"
                       "    #1 $display(\"%b\", {a, b, c, g[0].w, g[1].w});\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "00000\n10101\n11111\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ContAssignStatementSim, ReEvaluatedWhenAClockvarsSampleChanges) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit clk = 0;\n"
                       "  logic a = 0;\n"
                       "  wire y;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    input a;\n"
                       "  endclocking\n"
                       "  assign y = cb.a;\n"
                       "  always #5 clk = ~clk;\n"
                       "  initial begin\n"
                       "    #12 a = 1;\n"
                       "    #2 $display(\"%b\", y);\n"
                       "    #2 $display(\"%b\", y);\n"
                       "    $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n1\n$finish at time 16\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ContAssignStatementSim, ReEvaluatedWhenAStaticArraysElementIsWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    static int a[2];\n"
                       "  endclass\n"
                       "  wire [31:0] y;\n"
                       "  assign y = C::a[1] + 1;\n"
                       "  initial begin\n"
                       "    #1 C::a[1] = 4;\n"
                       "    #1 $display(\"%0d\", y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ContAssignStatementSim, AVariableSizeArrayFollowsItsWholeSource) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int q1 [$] = '{1, 2};\n"
          "  int e [] = '{3, 4};\n"
          "  int x [2] = '{8, 9};\n"
          "  int m1 [string] = '{\"a\": 1};\n"
          "  int q2 [$], q3 [$], q4 [$], q5 [$], d [];\n"
          "  int m2 [string];\n"
          "  assign q2 = q1;\n"
          "  assign q3 = x;\n"
          "  assign q4 = {q1, 7};\n"
          "  assign q5 = e;\n"
          "  assign d = {q1, 3};\n"
          "  assign m2 = m1;\n"
          "  initial begin\n"
          "    #1 $display(\"%0d %0d %0d %0d\", q2[1], q3[1], q4[2], q5[0]);\n"
          "    $display(\"%0d %0d\", d[2], m2[\"a\"]);\n"
          "    q1.push_front(5);\n"
          "    x[1] = 6;\n"
          "    e = '{9};\n"
          "    m1[\"b\"] = 4;\n"
          "    #1 $display(\"%0d %0d %0d %0d\", q2.size(), q3[1], q4.size(), "
          "q5.size());\n"
          "    $display(\"%0d %0d\", d.size(), m2.size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 9 7 3\n3 1\n3 6 4 1\n4 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NetOfAnotherScope, TakesSeveralDrivers) {
  ExpectEachPrints({
      {R"(interface bus;
  wire o;
endinterface
module t;
  bus b();
  assign b.o = 1;
  assign b.o = 0;
  initial #1 $display("%b", b.o);
endmodule
)",
       "x\n"},
      {R"(module m;
  wire o;
endmodule
module t;
  m b();
  assign b.o = 1;
  assign b.o = 0;
  initial #1 $display("%b", b.o);
endmodule
)",
       "x\n"},
      {R"(module m;
  wire o;
endmodule
module t;
  m u[2]();
  assign u[0].o = 0;
  assign u[1].o = 1;
  assign u[1].o = 0;
  initial #1 $display("%b %b", u[0].o, u[1].o);
endmodule
)",
       "0 x\n"},
      {R"(module leaf;
  wire o;
endmodule
module mid;
  leaf l();
endmodule
module t;
  mid m();
  assign m.l.o = 1;
  assign m.l.o = 0;
  initial #1 $display("%b", m.l.o);
endmodule
)",
       "x\n"},
      {R"(module m(output wire o);
endmodule
module t;
  wire w;
  m b(w);
  assign b.o = 1;
  assign b.o = 0;
  initial #1 $display("%b", b.o);
endmodule
)",
       "x\n"},
      {R"(interface bus;
  wire o;
endinterface
module m(bus b);
  assign b.o = 1;
  assign b.o = 0;
endmodule
module t;
  bus b();
  m u(b);
  initial #1 $display("%b", b.o);
endmodule
)",
       "x\n"},
      {R"(interface bus;
  wire o;
endinterface
module m(interface b);
  assign b.o = 1;
  assign b.o = 0;
endmodule
module t;
  bus b();
  m u(b);
  initial #1 $display("%b", b.o);
endmodule
)",
       "x\n"},
      {R"(module t;
  if (1) begin : g
    wire o;
  end
  assign g.o = 1;
  assign g.o = 0;
  initial #1 $display("%b", g.o);
endmodule
)",
       "x\n"},
      {R"(module t;
  for (genvar i = 0; i < 2; i++) begin : g
    wire o;
  end
  assign g[0].o = 0;
  assign g[1].o = 1;
  assign g[1].o = 0;
  initial #1 $display("%b %b", g[0].o, g[1].o);
endmodule
)",
       "0 x\n"},
      {R"(module m;
  wire o;
endmodule
module t;
  if (1) begin : g
    if (1) begin : h
      m u();
    end
    m v();
  end else begin : g
    logic v;
  end
  assign g.h.u.o = 1;
  assign g.h.u.o = 0;
  initial #1 $display("%b %b", g.h.u.o, g.v.o);
endmodule
)",
       "x z\n"},
      {R"(interface bus;
  wire struct packed {logic [1:0] hi, lo;} s;
endinterface
module t;
  bus b();
  assign b.s.hi = 2'b01;
  assign b.s.hi = 2'b01;
  assign b.s.lo = 2'b01;
  initial #1 $display("%b", b.s);
endmodule
)",
       "0101\n"},
      {R"(module t;
  wire a, b;
  assign t.a = 1;
  assign t.a = 1;
  assign $root.t.b = 1;
  assign $root.t.b = 0;
  initial #1 $display("%b %b", a, b);
endmodule
)",
       "1 x\n"},
      {R"(module m(output wire o);
  assign o = 1;
endmodule
module n(output wire o);
  assign o = 0;
endmodule
interface bus;
  wire o;
endinterface
module t;
  bus b();
  m u(.o(b.o));
  n v(.o(b.o));
  initial #1 $display("%b", b.o);
endmodule
)",
       "x\n"},
      {R"(wire [2:0] o;
module t;
  assign o[1] = 1;
  assign o[1] = 0;
  assign $unit::o[2] = 1;
  assign $unit::o[2] = 0;
  assign o[0] = 0;
  initial #1 $display("%b", o);
endmodule
)",
       "xx0\n"},
  });
}

TEST(PartOfAVariableAtAnOutputPort, LeavesTheOtherPartsFree) {
  ExpectEachPrints({
      {R"(module m(output wire o);
  assign o = 1;
endmodule
module t;
  logic [3:0] v;
  struct packed {logic a, b;} s;
  logic [1:0] w;
  m u(.o(v[0]));
  m x(.o(v[2]));
  m a[1:0](.o(w));
  m y(.o(s.b));
  assign v[3] = 1, s.a = w[0];
  initial v[1] = 0;
  initial #1 $display("%b %b %b", v, s.a, {1'b0, s.b});
endmodule
)",
       "1101 1 01\n"},
  });
}

TEST(SelectsInsideASlice, DISABLED_WritersOfOtherBitsKeepTheirValues) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  logic [3:0][1:0] v;
  logic [1:0] a [3:0];
  assign v[1:0] = 0;
  assign v[2] = 2'b11;
  assign v[3][1] = 0;
  assign v[3][0] = 0;
  assign a[3:2] = '{2'b01, 2'b00};
  initial a[1] = 2'b11;
  initial #1 $display("%b %b %b %b", v, a[3][0], a[2][0], a[1]);
endmodule
)",
                       f),
            "00110000 1 0 11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
