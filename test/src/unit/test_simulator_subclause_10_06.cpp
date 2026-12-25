#include <gtest/gtest.h>

#include <format>
#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ProceduralContinuousAssignSim, AssignRhsReevaluatesOnVariableChange) {
  SimFixture f;
  auto* q = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a, b, q;\n"
      "  initial begin\n"
      "    a = 8'd10;\n"
      "    b = 8'd20;\n"
      "    assign q = a + b;\n"
      "    #1;\n"
      "    a = 8'd100;\n"
      "  end\n"
      "endmodule\n",
      f, "q");
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(q->value.ToUint64(), 120u);
}

TEST(ProceduralContinuousAssignSim, ForceRhsReevaluatesOnVariableChange) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] b, c, a;\n"
      "  initial begin\n"
      "    b = 8'd1;\n"
      "    c = 8'd2;\n"
      "    force a = b + c;\n"
      "    #1;\n"
      "    b = 8'd50;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 52u);
}

TEST(ProceduralContinuousAssignSim,
     ForceReevaluatesOnFunctionCallArgumentChange) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] b, c, a;\n"
      "  function logic [7:0] dbl(input logic [7:0] x);\n"
      "    return x + x;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    b = 8'd1;\n"
      "    c = 8'd2;\n"
      "    force a = b + dbl(c);\n"
      "    #1;\n"
      "    c = 8'd10;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 21u);
}

TEST(ProceduralContinuousAssignSim, ForceReevaluatesForEachRhsVariableChange) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] b, c, a;\n"
      "  initial begin\n"
      "    b = 8'd1;\n"
      "    c = 8'd2;\n"
      "    force a = b + c;\n"
      "    #1; b = 8'd10;\n"
      "    #1; c = 8'd20;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 30u);
}

TEST(ProceduralContinuousAssignSim,
     ForceOfAConcatenationReevaluatesEachElementsSlice) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] x, y;\n"
      "  logic [11:0] a;\n"
      "  logic [3:0] b;\n"
      "  initial begin\n"
      "    a = 12'hAAA;\n"
      "    b = 4'hF;\n"
      "    x = 16'h1000;\n"
      "    y = 16'h0234;\n"
      "    force {a, b} = x + y;\n"
      "    #1;\n"
      "    x = 16'h4444;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);
  auto* b = f.ctx.FindVariable("b");
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(a->value.ToUint64(), 0x467u);
  EXPECT_EQ(b->value.ToUint64(), 0x8u);
}

TEST(ProceduralContinuousAssignSim, ForceFollowsAVariableItReadsByPath) {
  const char* src =
      "module sub; logic [7:0] x = 8'h01; endmodule\n"
      "module t;\n"
      "  sub u1();\n"
      "  struct packed { logic [7:0] f; } s;\n"
      "  logic [7:0] a, b;\n"
      "  initial begin\n"
      "    s.f = 8'h02;\n"
      "    force a = u1.x;\n"
      "    force b = s.f;\n"
      "    #1 u1.x = 8'h5a;\n"
      "    s.f = 8'h6b;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "a"), 0x5au);
  EXPECT_EQ(RunAndGet(src, "b"), 0x6bu);
}

TEST(ProceduralContinuousAssignSim, ForceAndAssignTakeTheTargetsWidth) {
  const char* src =
      "module t;\n"
      "  logic [7:0] a = 8'hFF, b = 8'h01;\n"
      "  logic [15:0] w, v;\n"
      "  wire [7:0] bus;\n"
      "  logic [7:0] hi;\n"
      "  initial begin\n"
      "    force w = a + b;\n"
      "    assign v = a + b;\n"
      "    force bus[7:4] = 2'sb11;\n"
      "    #1 hi = bus;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "w"), 0x0100u);
  EXPECT_EQ(RunAndGet(src, "v"), 0x0100u);
  EXPECT_EQ(RunAndGet(src, "hi") >> 4U, 0xFu);
}

TEST(ProceduralContinuousAssignSim, AssignAndForcePatchAnAndGateIntoAnOrGate) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic a, b, c, d;\n"
                       "  wire e;\n"
                       "  and and1 (e, a, b, c);\n"
                       "  initial begin\n"
                       "    $monitor(\"%0d d=%b,e=%b\", $stime, d, e);\n"
                       "    assign d = a & b & c;\n"
                       "    a = 1; b = 0; c = 1;\n"
                       "    #10;\n"
                       "    force d = (a | b | c);\n"
                       "    force e = (a | b | c);\n"
                       "    #10;\n"
                       "    release d;\n"
                       "    release e;\n"
                       "    #10 $finish;\n"
                       "  end\n"
                       "endmodule\n",
                       f)
                .find("0 d=0,e=0\n10 d=1,e=1\n20 d=0,e=0\n"),
            0u);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim, AReleasedNetTakesItsDriversValueAtOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic x, y;\n"
                       "  wire n;\n"
                       "  assign n = x;\n"
                       "  initial begin\n"
                       "    x = 0; y = 1;\n"
                       "    #1 force n = y;\n"
                       "    #1 x = 1; y = 0;\n"
                       "    #1 $display(\"%b\", n);\n"
                       "    release n;\n"
                       "    $display(\"%b\", n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim,
     InterfaceAndProgramProceduresAssignAndForce) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface I; logic v;\n"
                       "  initial begin\n"
                       "    v = 0; #1 force v = 1; #1 v = 0;\n"
                       "    #1 $display(\"I %b\", v);\n"
                       "    release v; v = 0; #1 $display(\"I %b\", v);\n"
                       "  end\n"
                       "endinterface\n"
                       "program p; logic w;\n"
                       "  initial begin\n"
                       "    assign w = 1; #1 w = 0; $display(\"P %b\", w);\n"
                       "    deassign w; w = 0; $display(\"P %b\", w);\n"
                       "    #10;\n"
                       "  end\n"
                       "endprogram\n"
                       "module t; I u(); p q(); endmodule\n",
                       f),
            "P 1\nP 0\nI 1\nI 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim, ForceAndAssignFollowTheElementsTheyRead) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int a [2] = '{1, 2};\n"
          "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "  int i;\n"
          "  int fc, fv, fm, ac, av;\n"
          "  task show;\n"
          "    #1 $display(\"%0d %0d %0d %0d %0d\", fc, fv, fm, ac, av);\n"
          "  endtask\n"
          "  initial begin\n"
          "    force fc = a[0];\n"
          "    force fv = a[i];\n"
          "    force fm = m[1][0];\n"
          "    assign ac = a[0] + 10;\n"
          "    assign av = a[i] + 10;\n"
          "    show();\n"
          "    a[0] = 5; m[1][0] = 7;\n"
          "    show();\n"
          "    i = 1;\n"
          "    show();\n"
          "    a[1] = 9;\n"
          "    show();\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 3 11 11\n5 5 7 15 15\n5 2 7 15 12\n5 9 7 15 19\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim,
     ForceFollowsAMemberOfAnElementAndAWholeArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct { int x; int y; } s [2];\n"
                       "  int a [2] = '{1, 2};\n"
                       "  int member, total;\n"
                       "  initial begin\n"
                       "    s[1].x = 3;\n"
                       "    force member = s[1].x;\n"
                       "    force total = a.sum();\n"
                       "    #1 $display(\"%0d %0d\", member, total);\n"
                       "    s[1].x = 8; a[1] = 20;\n"
                       "    #1 $display(\"%0d %0d\", member, total);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 3\n8 21\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim,
     ForceFollowsWhatAPackageAClassAndAnInstanceHold) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk; int v = 1; endpackage\n"
                       "class C; static int v = 2; endclass\n"
                       "module sub; int a [2] = '{3, 4}; endmodule\n"
                       "module t;\n"
                       "  sub u();\n"
                       "  int p, c, e;\n"
                       "  initial begin\n"
                       "    force p = pk::v;\n"
                       "    force c = C::v;\n"
                       "    force e = u.a[1];\n"
                       "    #1 $display(\"%0d %0d %0d\", p, c, e);\n"
                       "    pk::v = 5; C::v = 6; u.a[1] = 7;\n"
                       "    #1 $display(\"%0d %0d %0d\", p, c, e);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2 4\n5 6 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim, ForceFollowsWhatItReadsUnderTwoNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; static int v = 2; endclass\n"
                       "class D extends C; endclass\n"
                       "module t;\n"
                       "  int a [2] = '{1, 2};\n"
                       "  int e, c;\n"
                       "  initial begin\n"
                       "    force e = a[0] + $root.t.a[0];\n"
                       "    force c = C::v + D::v;\n"
                       "    #1 $display(\"%0d %0d\", e, c);\n"
                       "    a[0] = 5; D::v = 6;\n"
                       "    #1 $display(\"%0d %0d\", e, c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 4\n10 12\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim,
     ANetAConcatenationAndAnotherElementFollowAnElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] a [4] = '{8'h12, 8'h34, 8'h56, 8'h78};\n"
                       "  wire [7:0] n;\n"
                       "  logic [3:0] hi, lo;\n"
                       "  initial begin\n"
                       "    force n = a[2];\n"
                       "    force {hi, lo} = a[3];\n"
                       "    force a[0] = a[2];\n"
                       "    force a[1] = a[3];\n"
                       "    #1 $display(\"%h %h %h %h %h\", n, hi, lo, a[0], "
                       "a[1]);\n"
                       "    a[2] = 8'h9a; a[3] = 8'hbc;\n"
                       "    #1 $display(\"%h %h %h %h %h\", n, hi, lo, a[0], "
                       "a[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "56 7 8 56 78\n9a b c 9a bc\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim,
     ManyElementsForcedFromOthersOfTheirArraySettle) {
  std::string forces;
  for (int i = 0; i < 12; ++i) {
    forces += std::format("    force a[{}] = a[{}];\n", i, i + 12);
  }
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a [24];\n"
                       "  initial begin\n" +
                           forces +
                           "    #1;\n"
                           "    for (int i = 12; i < 24; i++) a[i] = i;\n"
                           "    #1 $display(\"%0d %0d %0d\", a[0], a[11], "
                           "a.sum());\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "12 23 420\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim,
     AnElementNoLongerCountsAfterReleaseAndDeassign) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; static int v = 2; endclass\n"
                       "module t;\n"
                       "  int a [2] = '{1, 2};\n"
                       "  int x, y, z;\n"
                       "  initial begin\n"
                       "    force x = a[0];\n"
                       "    assign y = a[0];\n"
                       "    force z = C::v;\n"
                       "    #1 a[0] = 4; C::v = 5;\n"
                       "    #1 release x; deassign y; release z;\n"
                       "    a[0] = 9; C::v = 9;\n"
                       "    #1 $display(\"%0d %0d %0d\", x, y, z);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4 4 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim,
     AForceAndAnAssignReadTheInstanceTheyStandIn) {
  for (const std::string& outer :
       {std::string(), std::string("  int a = 50;\n")}) {
    SimFixture f;
    EXPECT_EQ(RunCapture("module sub;\n"
                         "  int a = 1, b, c;\n"
                         "  initial begin force b = a; assign c = a; end\n"
                         "endmodule\n"
                         "module t;\n" +
                             outer +
                             "  sub u();\n"
                             "  initial begin\n"
                             "    #1 u.a = 5;\n"
                             "    #1 $display(\"%0d %0d\", u.b, u.c);\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "5 5\n")
        << outer;
    EXPECT_FALSE(f.diag.HasErrors()) << outer;
  }
}

TEST(ProceduralContinuousAssignSim,
     AnElementAnotherInstanceChangesIsReadInItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  int a [2] = '{1, 2};\n"
                       "  int b;\n"
                       "  initial force b = a[0];\n"
                       "endmodule\n"
                       "module t;\n"
                       "  int a [2] = '{50, 60};\n"
                       "  sub u();\n"
                       "  initial begin\n"
                       "    #1 u.a[0] = 5;\n"
                       "    #1 $display(\"%0d\", u.b);\n"
                       "    a[0] = 70;\n"
                       "    #1 $display(\"%0d\", u.b);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5\n5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim,
     AnAssignAReleaseBringsBackReadsItsOwnInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  int a = 1, q;\n"
                       "  initial assign q = a;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  int a = 50;\n"
                       "  sub u();\n"
                       "  initial begin\n"
                       "    #1 force u.q = 7;\n"
                       "    #1 u.a = 3;\n"
                       "    #1 $display(\"%0d\", u.q);\n"
                       "    release u.q;\n"
                       "    #1 $display(\"%0d\", u.q);\n"
                       "    u.a = 4;\n"
                       "    #1 $display(\"%0d\", u.q);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7\n3\n4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim, AForceReadsTheBlockItStandsIn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int x = 90, y = 91, h;\n"
                       "  if (1) begin : g\n"
                       "    int x = 1;\n"
                       "    int k;\n"
                       "    initial force k = x;\n"
                       "  end\n"
                       "  initial begin : blk\n"
                       "    static int y = 2;\n"
                       "    force h = y;\n"
                       "    #10;\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 g.x = 5; blk.y = 6;\n"
                       "    #1 $display(\"%0d %0d\", g.k, h);\n"
                       "    x = 92; y = 93;\n"
                       "    #1 $display(\"%0d %0d\", g.k, h);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 6\n5 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim, AForceInAMethodReadsItsClassAndObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int w, s;\n"
                       "  int p = 70, sp = 71;\n"
                       "  class C;\n"
                       "    int p = 1;\n"
                       "    static int sp = 2;\n"
                       "    task go(); force w = p; force s = sp; endtask\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    c.go();\n"
                       "    #1 $display(\"%0d %0d\", w, s);\n"
                       "    c.p = 5; C::sp = 6;\n"
                       "    #1 $display(\"%0d %0d\", w, s);\n"
                       "    p = 80; sp = 81;\n"
                       "    #1 $display(\"%0d %0d\", w, s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2\n5 6\n5 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim, AForceKeepsTheObjectItReads) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int w, v;\n"
                       "  class C;\n"
                       "    int p = 1;\n"
                       "    static int sp = 2;\n"
                       "    task go(); force w = this.p + sp; endtask\n"
                       "    task put(); assign v = this.p + sp; endtask\n"
                       "  endclass\n"
                       "  C c, d;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    c.go();\n"
                       "    c = new;\n"
                       "    c.p = 100;\n"
                       "    c.put();\n"
                       "    force v = 0;\n"
                       "    c = null;\n"
                       "    #1 d = new;\n"
                       "    #1 C::sp = 10;\n"
                       "    release v;\n"
                       "    #1 $display(\"%0d %0d\", w, v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "11 110\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ProceduralContinuousAssignSim,
     AFunctionAForceInAPackagesMethodCallsKeepsItsStaticLocal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  int v = 1, w;\n"
                       "  function int total(int x);\n"
                       "    static int sum = 0;\n"
                       "    sum += x;\n"
                       "    return sum;\n"
                       "  endfunction\n"
                       "  class C;\n"
                       "    task go(); force w = total(v); endtask\n"
                       "  endclass\n"
                       "endpackage\n"
                       "module t;\n"
                       "  pk::C c;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    c.go();\n"
                       "    #1 pk::v = 5;\n"
                       "    #1 $display(\"%0d\", pk::w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
