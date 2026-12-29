#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_lower_run.h"
#include "helpers_nonblocking_swap.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(NonblockingAssignSim, OrderingPreservedAcrossInitials) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  initial begin\n"
      "    a = 8'd99;\n"
      "    #8 a <= #8 8'd1;\n"
      "  end\n"
      "  initial begin\n"
      "    #12 a <= #4 8'd0;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 0u);
}

TEST(NonblockingAssignSim, BlockingEventsFromNbaProcessedAfter) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic clk;\n"
      "  logic q = 0;\n"
      "  logic post_q;\n"
      "  initial begin\n"
      "    clk = 0;\n"
      "    post_q = 0;\n"
      "    #1 clk = 1;\n"
      "  end\n"
      "  always_ff @(posedge clk) q <= 1;\n"
      "  always @(q) post_q = q;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("q")->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("post_q")->value.ToUint64(), 1u);
}

TEST(NonblockingAssignSim, ProceduralFlowNotBlockedBySubsequent) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] tgt;\n"
      "  logic [7:0] sample;\n"
      "  initial begin\n"
      "    tgt = 8'd5;\n"
      "    tgt <= 8'd99;\n"
      "    sample = tgt;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("sample")->value.ToUint64(), 5u);
  EXPECT_EQ(f.ctx.FindVariable("tgt")->value.ToUint64(), 99u);
}

TEST(NonblockingAssignSim, LhsRequiringEvaluationBindsAtScheduleTime) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] arr [0:1];\n"
      "  int idx;\n"
      "  initial begin\n"
      "    arr[0] = 8'd0;\n"
      "    arr[1] = 8'd0;\n"
      "    idx = 0;\n"
      "    arr[idx] <= 8'hAA;\n"
      "    idx = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_EQ(f.ctx.FindVariable("arr[0]")->value.ToUint64(), 0xAAu);
  EXPECT_EQ(f.ctx.FindVariable("arr[1]")->value.ToUint64(), 0u);
}

TEST(NonblockingAssignSim, SwapExchangesValuesInTwoSteps) {
  SimFixture f;
  ExpectNonblockingPairExchangesValues(f);
}

TEST(NonblockingAssignSim, DelayedNbasToSameVarDoNotCancelEachOther) {
  SimFixture f;
  auto* design = ElaborateLowerRun(f,
                                   "module t;\n"
                                   "  logic r1;\n"
                                   "  logic [2:0] i;\n"
                                   "  logic s0, s1, s2, s3;\n"
                                   "  initial begin\n"
                                   "    for (i = 0; i <= 5; i = i + 1)\n"
                                   "      r1 <= #(i * 10) i[0];\n"
                                   "  end\n"
                                   "  initial begin\n"
                                   "    #5  s0 = r1;\n"
                                   "    #10 s1 = r1;\n"
                                   "    #10 s2 = r1;\n"
                                   "    #10 s3 = r1;\n"
                                   "  end\n"
                                   "endmodule\n");
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(f.ctx.FindVariable("s0")->value.ToUint64(), 0u);
  EXPECT_EQ(f.ctx.FindVariable("s1")->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("s2")->value.ToUint64(), 0u);
  EXPECT_EQ(f.ctx.FindVariable("s3")->value.ToUint64(), 1u);
}

TEST(NonblockingAssignSim, ConcatenationTargetDistributesToItsElements) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    a = 8'hA5;\n"
      "    b = 8'h5A;\n"
      "    {a, b} <= 16'h1234;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 0x12u}, {"b", 0x34u}});
}

TEST(NonblockingAssignSim, ConcatenationTargetIsWrittenInTheNbaRegion) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  logic [7:0] sample;\n"
      "  initial begin\n"
      "    a = 8'd5;\n"
      "    b = 8'd6;\n"
      "    {a, b} <= 16'h1234;\n"
      "    sample = a;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"sample", 5u}, {"a", 0x12u}, {"b", 0x34u}});
}

TEST(NonblockingAssignSim, AssignmentPatternTargetDistributesToItsElements) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b; logic [1:0][7:0] v = 16'h5678;\n"
      "  initial begin\n"
      "    a = 8'hC3;\n"
      "    b = 8'h3C;\n"
      "    '{a, b} <= v;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors) << "source reported an elaboration error";
  LowerRunAndCheck(f, design, {{"a", 0x56u}, {"b", 0x78u}});
}

TEST(NonblockingAssignSim,
     TypedAssignmentPatternTargetDistributesToItsElements) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  typedef struct packed { logic [7:0] hi; logic [7:0] lo; } pair_t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    a = 8'h11;\n"
      "    b = 8'h22;\n"
      "    pair_t'{a, b} <= 16'hBEEF;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors) << "source reported an elaboration error";
  LowerRunAndCheck(f, design, {{"a", 0xBEu}, {"b", 0xEFu}});
}

TEST(NonblockingAssignSim, ConcatenationTargetWritesOnlyTheBitsASelectNames) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    a = 8'hF0;\n"
      "    b = 8'hFF;\n"
      "    {a[3:0], b} <= 12'h9AB;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 0xF9u}, {"b", 0xABu}});
}

TEST(NonblockingAssignSim,
     ConcatenationTargetSelectElementWakesAnEventControlOnItsVariable) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a, b;\n"
      "  int wakes;\n"
      "  initial begin\n"
      "    wakes = 0;\n"
      "    #1 a = 8'h50;\n"
      "    b = 8'h0F;\n"
      "    #1 {a[3:0], b} <= 12'h6C7;\n"
      "  end\n"
      "  always @(a) wakes = wakes + 1;\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"wakes", 2u}, {"a", 0x56u}, {"b", 0xC7u}});
}

TEST(NonblockingAssignSim,
     SelectTargetWithANegativeBoundWritesInRangeBitsOnly) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  logic [7:0] b;\n"
      "  initial begin\n"
      "    a = 8'h00;\n"
      "    b = 8'h00;\n"
      "    a[1:-2] <= 4'b1101;\n"
      "    b[1:-2] = 4'b1101;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 0x03u}, {"b", 0x03u}});
  auto* a = f.ctx.FindVariable("a");
  auto* b = f.ctx.FindVariable("b");
  ASSERT_NE(a, nullptr);
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(a->value.ToUint64(), b->value.ToUint64());
}

TEST(NonblockingAssignSim, SelectTargetRunningOffLowEndWritesItsOwnHighBits) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  initial begin\n"
      "    a = 8'h00;\n"
      "    a[1 -: 4] <= 4'b1101;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 0x03u}});
}

TEST(NonblockingAssignSim,
     SelectTargetResolvesItsIndicesAgainstTheDeclaredRange) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [15:8] a;\n"
      "  initial begin\n"
      "    a = 8'h00;\n"
      "    a[9:8] <= 2'b11;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 0x03u}});
}

TEST(NonblockingAssignSim, SelectTargetRunningOffHighEndStillTakesItsLowBits) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  initial begin\n"
      "    a = 8'h00;\n"
      "    a[9:6] <= 4'b1101;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"a", 0x40u}});
}

TEST(NonblockingAssignSim, MultidimElementTargetWritesTheElement) {
  SimFixture f;
  auto* elem = RunAndFindVar(
      "module t;\n"
      "  int A[2][3];\n"
      "  initial begin\n"
      "    A[1][2] <= 43;\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n",
      f, "A[1][2]");
  ASSERT_NE(elem, nullptr);
  EXPECT_EQ(elem->value.ToUint64(), 43u);
}

TEST(NonblockingAssignSim, MultidimElementTargetLeavesTheArrayBaseAlone) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int A[2][3];\n"
      "  initial begin\n"
      "    A[1][2] <= 43;\n"
      "    A[0][1] <= 5;\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"A", 0u}, {"A[1][2]", 43u}, {"A[0][1]", 5u}});
}

TEST(NonblockingAssignSim, ClassPropertyTargetReceivesTheScheduledWrite) {
  SimFixture f;
  auto* sampled = RunAndFindVar(
      "class C;\n"
      "  logic [7:0] f;\n"
      "endclass\n"
      "module t;\n"
      "  C h;\n"
      "  logic [7:0] r;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    h.f = 8'h11;\n"
      "    h.f <= 8'hA5;\n"
      "    #1 r = h.f;\n"
      "  end\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(sampled, nullptr);
  EXPECT_EQ(sampled->value.ToUint64(), 0xA5u);
}

TEST(NonblockingAssignSim, ClassHandleInTheTargetIsResolvedAtScheduleTime) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  logic [7:0] f;\n"
      "endclass\n"
      "module t;\n"
      "  C h;\n"
      "  C other;\n"
      "  C keep;\n"
      "  logic [7:0] r;\n"
      "  logic [7:0] seen;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    other = new;\n"
      "    keep = h;\n"
      "    h.f = 8'h11;\n"
      "    other.f = 8'h22;\n"
      "    h.f <= 8'hA5;\n"
      "    h = other;\n"
      "    #1 r = keep.f;\n"
      "    seen = other.f;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors) << "source reported an elaboration error";
  LowerRunAndCheck(f, design, {{"r", 0xA5u}, {"seen", 0x22u}});
}

TEST(NonblockingAssignSim, PropertyNamedBareOrThroughThisInAMethod) {
  auto val = RunAndGet(
      "module t;\n"
      "  int mv;\n"
      "  int result;\n"
      "  class C;\n"
      "    int x, y;\n"
      "    function void f();\n"
      "      x <= 71;\n"
      "      this.y <= 72;\n"
      "      mv <= 73;\n"
      "    endfunction\n"
      "  endclass\n"
      "  C h;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    h.f();\n"
      "    #1 result = h.x * 10000 + h.y * 100 + mv;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(val, 717273u);
}

TEST(NonblockingAssignSim, PropertyNamedInAClassTaskWithAndWithoutADelay) {
  auto val = RunAndGet(
      "module t;\n"
      "  int result;\n"
      "  class C;\n"
      "    int z, w;\n"
      "    int seen;\n"
      "    task run();\n"
      "      this.z <= 5;\n"
      "      w <= #2 9;\n"
      "      #1 seen = z * 10 + w;\n"
      "      #1 seen = seen * 10 + w;\n"
      "    endtask\n"
      "  endclass\n"
      "  C h;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    h.run();\n"
      "    #1 result = h.seen * 100 + h.z * 10 + h.w;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(val, 50059u);
}

TEST(NonblockingAssignSim, BitSelectIndexEvaluatedOnce) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  int i;\n"
      "  initial begin\n"
      "    v = 8'h00;\n"
      "    v[i++] <= 1'b1;\n"
      "    #1 $display(\"%0d %b\", i, v);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 00000001\n");
}

TEST(NonblockingAssignSim, AnEventControlledUpdateKeepsTheIndexOfItsExecution) {
  const char* src =
      "module t;\n"
      "  logic [7:0] arr[0:1];\n"
      "  int idx;\n"
      "  event e;\n"
      "  logic [7:0] a0, a1;\n"
      "  initial begin\n"
      "    arr[0] = 0; arr[1] = 0; idx = 0;\n"
      "    arr[idx] <= @(e) 8'hAA;\n"
      "    idx = 1;\n"
      "    #1 ->e;\n"
      "    #1 a0 = arr[0]; a1 = arr[1];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a0"), 0xAAu);
  EXPECT_EQ(RunAndGet(src, "a1"), 0u);
}

TEST(NonblockingAssignSim,
     AConcatenationElementsHandleAndIndexAreTheExecutions) {
  const char* src =
      "class C; logic [7:0] f; endclass\n"
      "package p;\n"
      "  typedef struct { logic [7:0] f; } s_t;\n"
      "  s_t arr[2];\n"
      "endpackage\n"
      "module t;\n"
      "  typedef struct { logic [7:0] f; } s_t;\n"
      "  C h, first, other;\n"
      "  s_t arr[2];\n"
      "  int i;\n"
      "  logic [7:0] b, c, d;\n"
      "  logic [7:0] first_f, other_f, a0, a1, p0, p1;\n"
      "  initial begin\n"
      "    first = new; other = new; h = first;\n"
      "    first.f = 0; other.f = 0; arr[0].f = 0; arr[1].f = 0; i = 0;\n"
      "    p::arr[0].f = 0; p::arr[1].f = 0;\n"
      "    {h.f, b} <= 16'hAA55;\n"
      "    {arr[i].f, c} <= 16'hBB66;\n"
      "    {p::arr[i].f, d} <= 16'hCC77;\n"
      "    h = other; i = 1;\n"
      "    #1 first_f = first.f; other_f = other.f; a0 = arr[0].f; a1 = "
      "arr[1].f;\n"
      "    p0 = p::arr[0].f; p1 = p::arr[1].f;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "first_f"), 0xAAu);
  EXPECT_EQ(RunAndGet(src, "other_f"), 0u);
  EXPECT_EQ(RunAndGet(src, "a0"), 0xBBu);
  EXPECT_EQ(RunAndGet(src, "a1"), 0u);
  EXPECT_EQ(RunAndGet(src, "p0"), 0xCCu);
  EXPECT_EQ(RunAndGet(src, "p1"), 0u);
}

TEST(NonblockingAssignSim,
     IntraAssignmentDelayWritesTheInstanceTheVirtualInterfaceHeldAtExecution) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface I; logic s = 0; endinterface\n"
                       "module t;\n"
                       "  I i1(), i2();\n"
                       "  virtual I v;\n"
                       "  initial begin\n"
                       "    v = i1;\n"
                       "    v.s <= #5 1;\n"
                       "    #2 v = i2;\n"
                       "    #5 $display(\"%b %b\", i1.s, i2.s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingAssignSim, IntraAssignmentDelaysOfBlockingAndNonblockingForms) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a, b, c, d, e, g;\n"
                       "  initial begin a = #10 1; b = #2 0; c = #4 1; end\n"
                       "  initial begin d <= #10 1; e <= #2 0; g <= #4 1; end\n"
                       "  initial begin\n"
                       "    #3 $display(\"%b%b%b %b%b%b\", a, b, c, d, e, g);\n"
                       "    #2 $display(\"%b%b%b %b%b%b\", a, b, c, d, e, g);\n"
                       "    #6 $display(\"%b%b%b %b%b%b\", a, b, c, d, e, g);\n"
                       "    #2 $display(\"%b%b%b %b%b%b\", a, b, c, d, e, g);\n"
                       "    #4 $display(\"%b%b%b %b%b%b\", a, b, c, d, e, g);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "xxx x0x\nxxx x01\n1xx 101\n10x 101\n101 101\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingAssignSim, EqualDelayUpdatesOfOneBlockLandInExecutionOrder) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a;\n"
                       "  initial a = 1;\n"
                       "  initial begin a <= #4 0; a <= #4 1; end\n"
                       "  initial #5 $display(\"%b\", a);\n"
                       "endmodule\n",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kMethodNbaClasses =
    "class K;\n"
    "  logic [63:0] a;\n"
    "  logic [63:0] c;\n"
    "  static logic [7:0] s;\n"
    "  task n1(); a <= '1; endtask\n"
    "  task n2(); {c, s} <= 72'h12_3456_789A_BCDE_F0AB; endtask\n"
    "endclass\n";

constexpr std::string_view kMethodNbaRun =
    "  K k;\n"
    "  initial begin\n"
    "    k = new; k.a = 0; k.c = 0;\n"
    "    k.n1();\n"
    "    $display(\"%h\", k.a);\n"
    "    #1 $display(\"%h\", k.a);\n"
    "    k.n2();\n"
    "    #1 $display(\"%h %h\", k.c, K::s);\n";

TEST(NonblockingAssignSim, AMethodsNonblockingWriteUpdatesThePropertyItNames) {
  const std::string kClasses(kMethodNbaClasses);
  const std::string kPlaces[] = {
      kClasses + "module m;\n",
      "package pk;\n" + kClasses + "endpackage\nmodule m;\n  import pk::*;\n",
      "module m;\n" + kClasses,
  };
  const std::string kExpected =
      "0000000000000000\n"
      "ffffffffffffffff\n"
      "123456789abcdef0 ab\n";
  for (const std::string& place : kPlaces) {
    for (bool module_vars : {false, true}) {
      std::string source = place;
      if (module_vars)
        source += "  logic [31:0] a; logic [7:0] c; logic [15:0] s;\n";
      source += std::string(kMethodNbaRun);
      if (module_vars) source += "    $display(\"%h %h %h\", a, c, s);\n";
      source += "  end\nendmodule\n";
      SCOPED_TRACE(source);
      SimFixture f;
      EXPECT_EQ(RunCapture(source, f),
                module_vars ? kExpected + "xxxxxxxx xx xxxx\n" : kExpected);
      EXPECT_FALSE(f.diag.HasErrors());
    }
  }
}

TEST(NonblockingAssignSim,
     EachWholeUnpackedArrayTargetTakesItsValueInTheNbaRegion) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  typedef struct {int k; byte b;} s_t;\n"
                "  typedef int a3_t [3];\n"
                "  int a [3];\n"
                "  int b [3];\n"
                "  int c [2][3];\n"
                "  int e [2][3];\n"
                "  int d1 [];\n"
                "  int d2 [];\n"
                "  int q1 [$];\n"
                "  int q2 [$];\n"
                "  string sa [2];\n"
                "  string sb [2];\n"
                "  s_t ta [2];\n"
                "  s_t tb [2];\n"
                "  int h [6];\n"
                "  int g [3];\n"
                "  int p [3];\n"
                "  int k [3];\n"
                "  function automatic a3_t f();\n"
                "    return '{7, 8, 9};\n"
                "  endfunction\n"
                "  initial begin\n"
                "    a[0] = 4; a[1] = 5; a[2] = 6;\n"
                "    c[1][2] = 7;\n"
                "    d1 = new[2];\n"
                "    d1[1] = 2;\n"
                "    q1.push_back(3);\n"
                "    sa[1] = \"hi\";\n"
                "    ta[1] = '{5, 8'h7};\n"
                "    h[1] = 5; h[3] = 7;\n"
                "    b <= a;\n"
                "    e <= c;\n"
                "    d2 <= d1;\n"
                "    q2 <= q1;\n"
                "    sb <= sa;\n"
                "    tb <= ta;\n"
                "    g <= h[1:3];\n"
                "    p <= '{1, 2, 3};\n"
                "    k <= f();\n"
                "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", b[0], "
                "e[1][2], d2.size(), q2.size(), sb[1].len(), tb[1].k, g[0], "
                "p[1], k[2]);\n"
                "    #1 $display(\"%0d %0d %0d %0d %0d %0d %s %0d %0d\", b[0], "
                "b[2], e[1][2], d2.size(), d2[1], q2[0], sb[1], tb[1].k, "
                "tb[1].b);\n"
                "    $display(\"%0d %0d %0d %0d\", g[0], g[2], p[1], k[2]);\n"
                "  end\n"
                "endmodule\n",
                f),
            "0 0 0 0 0 0 0 0 0\n4 6 7 2 2 3 hi 5 7\n5 7 2 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingAssignSim,
     AnArrayUpdateIsSampledAtItsStatementAndKeepsItsOrder) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a [3];\n"
                       "  int b [3];\n"
                       "  int r [3];\n"
                       "  int v [3];\n"
                       "  int w [3];\n"
                       "  event go;\n"
                       "  int x [3];\n"
                       "  initial begin\n"
                       "    @(w[1]);\n"
                       "    $display(\"woke %0d at %0d\", w[1], $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1;\n"
                       "    a[0] = 1; a[1] = 2; a[2] = 3;\n"
                       "    b[0] = 4; b[1] = 5; b[2] = 6;\n"
                       "    a <= b;\n"
                       "    b <= a;\n"
                       "    r <= a;\n"
                       "    r[1] = 9;\n"
                       "    v <= a;\n"
                       "    v <= b;\n"
                       "    w <= #2 b;\n"
                       "    x <= @(go) b;\n"
                       "    $display(\"%0d %0d %0d %0d\", a[0], b[0], r[1], "
                       "v[1]);\n"
                       "    #1 $display(\"%0d %0d %0d %0d %0d %0d %0d\", a[0], "
                       "a[2], b[0], b[2], r[1], v[1], x[0]);\n"
                       "    #4 -> go;\n"
                       "    #1 $display(\"%0d %0d\", x[0], x[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 4 9 0\n4 6 1 3 2 5 0\nwoke 5 at 3\n4 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingAssignSim,
     AnArrayOfQueuesOrAQueueOfQueuesTakesItsValueInTheNbaRegion) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int y [$];\n"
                       "  int x [2][$];\n"
                       "  int z [2][$];\n"
                       "  int q [$][$];\n"
                       "  int b2 [2][$];\n"
                       "  int q1 [$];\n"
                       "  int q2 [$];\n"
                       "  initial begin\n"
                       "    y.push_back(4); y.push_back(5);\n"
                       "    x[1].push_back(6);\n"
                       "    q1.push_back(1);\n"
                       "    q2.push_back(2); q2.push_back(3);\n"
                       "    z <= x;\n"
                       "    z[0] <= y;\n"
                       "    q <= '{y, y};\n"
                       "    b2 <= {q1, q2};\n"
                       "    $display(\"%0d %0d %0d %0d\", z[1].size(), "
                       "z[0].size(), q.size(), b2[1].size());\n"
                       "    #1 $display(\"%0d %0d %0d %0d %0d %0d %0d\", "
                       "z[1][0], z[0][1], z[0].size(), q.size(), q[1][1], "
                       "b2[1][1], b2[0].size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0 0 0\n6 5 2 2 5 3 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingAssignSim,
     ASubarrayOrASliceTargetTakesItsElementsInTheNbaRegion) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int m [2][3];\n"
                       "  int r [3];\n"
                       "  int a [6];\n"
                       "  int w [4];\n"
                       "  initial begin\n"
                       "    r[0] = 1; r[1] = 2; r[2] = 3;\n"
                       "    w[1] = 8; w[2] = 9;\n"
                       "    m[0][0] = 4;\n"
                       "    a[0] = 5;\n"
                       "    m[1] <= r;\n"
                       "    a[1:3] <= r;\n"
                       "    a[4:5] <= w[1:2];\n"
                       "    $display(\"%0d %0d %0d\", m[1][0], a[1], a[4]);\n"
                       "    #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", "
                       "m[1][0], m[1][2], m[0][0], a[1], a[3], a[4], a[5], "
                       "a[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0 0\n1 3 4 1 3 8 9 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingAssignSim,
     AnArrayNamedThroughAPackageAnInstanceOrAClassTakesItsValueLater) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  int pa [3];\n"
                 "  int pq [$];\n"
                 "endpackage\n"
                 "module u;\n"
                 "  int ua [3];\n"
                 "endmodule\n"
                 "module t;\n"
                 "  class C;\n"
                 "    int ca [3];\n"
                 "    int cq [$];\n"
                 "    int cm [2][3];\n"
                 "    int cy [2][$];\n"
                 "    int cd [];\n"
                 "    static int sa [3];\n"
                 "    task put(int v [3]);\n"
                 "      ca <= v;\n"
                 "      $display(\"%0d\", ca[2]);\n"
                 "      #1 $display(\"%0d\", ca[2]);\n"
                 "    endtask\n"
                 "  endclass\n"
                 "  C c;\n"
                 "  C c0;\n"
                 "  C c2;\n"
                 "  int a [3];\n"
                 "  int q [$];\n"
                 "  u inst();\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    c2 = new;\n"
                 "    c0 = c;\n"
                 "    a[0] = 4; a[1] = 5; a[2] = 6;\n"
                 "    q.push_back(7); q.push_back(8);\n"
                 "    p::pa <= a;\n"
                 "    p::pq <= q;\n"
                 "    inst.ua <= a;\n"
                 "    c.ca <= a;\n"
                 "    c.cq <= q;\n"
                 "    c.cm[1] <= a;\n"
                 "    c.cy[1] <= q;\n"
                 "    c.cd <= a;\n"
                 "    C::sa <= a;\n"
                 "    c = c2;\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", "
                 "p::pa[1], p::pq.size(), inst.ua[1], c0.ca[1], "
                 "c0.cq.size(), c0.cm[1][2], c0.cy[1].size(), c0.cd.size(), "
                 "C::sa[1]);\n"
                 "    #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", "
                 "p::pa[1], p::pq[1], inst.ua[2], c0.ca[1], c0.cq[1], "
                 "c0.cm[1][2], c0.cy[1][0], c0.cd[2], C::sa[0], c2.ca[1]);\n"
                 "    c2.put(a);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 0 0 0 0 0 0 0 0\n5 8 6 5 8 6 7 6 4 0\n0\n6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingAssignSim,
     ADynamicArrayOfTheWrongSizeLeavesAFixedArrayTargetAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int ca [2];\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  int src [];\n"
                       "  int dst [2];\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    src = new[3];\n"
                       "    dst[0] = 99;\n"
                       "    c.ca[0] = 97;\n"
                       "    dst <= src;\n"
                       "    c.ca <= src;\n"
                       "    dst[0] = 98;\n"
                       "    c.ca[0] = 98;\n"
                       "    #1 $display(\"%0d %0d\", dst[0], c.ca[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "98 98\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 13, "7.6"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 14, "7.6"));
}

TEST(NonblockingAssignSim, AWholeArrayTakesItsSampledValueOverALaterWrite) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C;\n"
          "    int ca [2];\n"
          "    static int sa [2];\n"
          "    int cq [$];\n"
          "    int cy [3][$];\n"
          "  endclass\n"
          "  C c;\n"
          "  int b [2];\n"
          "  int q [$];\n"
          "  int qq [$][$];\n"
          "  int x [3][$];\n"
          "  initial begin\n"
          "    c = new;\n"
          "    b[0] = 1; b[1] = 2;\n"
          "    c.ca[0] = 3; c.ca[1] = 4;\n"
          "    C::sa[0] = 5; C::sa[1] = 6;\n"
          "    c.cq.push_back(1);\n"
          "    c.cy[0].push_back(4);\n"
          "    q.push_back(7);\n"
          "    qq.push_back(q);\n"
          "    x[1].push_back(8); x[1].push_back(9); x[2].push_back(5);\n"
          "    b <= b;\n"
          "    c.ca <= c.ca;\n"
          "    C::sa <= C::sa;\n"
          "    q <= q;\n"
          "    qq <= qq;\n"
          "    c.cy <= x;\n"
          "    b[1] = 9;\n"
          "    c.ca[1] = 9;\n"
          "    C::sa[1] = 9;\n"
          "    q.push_back(9);\n"
          "    qq[0].push_back(9);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", b[1], c.ca[1], "
          "C::sa[1], q.size(), qq[0].size(), c.cy[0].size(), "
          "c.cy[1].size());\n"
          "    #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", b[1], "
          "c.ca[1], C::sa[1], q.size(), qq[0].size(), c.cy[0].size(), "
          "c.cy[1].size(), c.cy[2].size(), c.cy[1][1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "9 9 9 2 2 1 0\n2 4 6 1 1 0 2 1 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingAssignSim, AForcedElementKeepsItsValueOverAWholeArrayUpdate) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a [2];\n"
                       "  int b [2];\n"
                       "  initial begin\n"
                       "    a[0] = 1; a[1] = 2;\n"
                       "    b <= a;\n"
                       "    force b[1] = 7;\n"
                       "    #1 $display(\"%0d %0d\", b[0], b[1]);\n"
                       "    release b[1];\n"
                       "    $display(\"%0d\", b[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 7\n7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingAssignSim, AStructureMemberArrayTakesTheSampledArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int a [3]; int m [2][3]; } s_t;\n"
                       "  s_t st;\n"
                       "  int r [3], q [$];\n"
                       "  logic clk = 0;\n"
                       "  initial begin\n"
                       "    st.a = '{1, 2, 3}; r = '{4, 5, 6}; q = '{7, 8};\n"
                       "    st.a <= r; r <= st.a; st.m[1] <= r;\n"
                       "    #1 $display(\"%0d %0d %0d %0d %0d\", st.a[0], "
                       "st.a[2], r[0], r[2], st.m[1][1]);\n"
                       "    st.a <= @(posedge clk) r;\n"
                       "    st.a <= q;\n"
                       "    #1 $display(\"%0d %0d\", st.a[0], st.a[2]);\n"
                       "    clk = 1;\n"
                       "    #1 $display(\"%0d %0d\", st.a[0], st.a[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4 6 1 3 5\n4 6\n1 3\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 11, "7.6"));
}

TEST(NonblockingAssignSim, ASelectOfAPropertyKeepsTheObjectItNamed) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface ifc; logic [3:0] bus; endinterface\n"
          "module t;\n"
          "  class C;\n"
          "    int a[3];\n"
          "    bit [7:0] v;\n"
          "    static int sa[2];\n"
          "    virtual ifc vif;\n"
          "    task bare(); a[1] <= 5; v[3:0] <= 6; sa[1] <= 7; endtask\n"
          "    task self(); this.a[2] <= 8; this.v[7:4] <= 9; endtask\n"
          "    task drive(); vif.bus[1] <= 1; endtask\n"
          "  endclass\n"
          "  class D extends C;\n"
          "    task up(); super.a[0] <= 4; endtask\n"
          "  endclass\n"
          "  task automatic put(C c); c.a[1] <= 21; c.v[7:4] <= 2; endtask\n"
          "  ifc i();\n"
          "  int a[3];\n"
          "  D d = new;\n"
          "  C e = new, o;\n"
          "  struct { C h; } s;\n"
          "  initial begin\n"
          "    i.bus = 0;\n"
          "    d.vif = i;\n"
          "    d.bare(); d.self(); d.up(); d.drive();\n"
          "    #1 $display(\"%0d %0d %0d %h\", d.a[0], d.a[1], d.a[2], d.v);\n"
          "    $display(\"%0d %0d %b\", C::sa[1], a[1], i.bus);\n"
          "    o = d;\n"
          "    o.a[1] <= #1 31; o.v[3:0] <= #1 3;\n"
          "    o = e;\n"
          "    put(o);\n"
          "    #2 $display(\"%0d %h %0d %h\", d.a[1], d.v, e.a[1], e.v);\n"
          "    s.h = d; s.h.a[2] <= #1 41; s.h.v[3:0] <= #1 4; s.h = e;\n"
          "    #2 $display(\"%0d %h %0d %h\", d.a[2], d.v, e.a[2], e.v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "4 5 8 96\n7 0 0010\n31 93 21 20\n41 94 0 20\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
