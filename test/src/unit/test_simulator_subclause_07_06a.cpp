#include <gtest/gtest.h>

#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_net_body_places.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(ArrayAssignmentSimulation, WholeArrayCopyEndToEnd) {
  auto v = RunAndGet(
      "module t;\n"
      "  int a[4];\n"
      "  int b[4];\n"
      "  int result;\n"
      "  initial begin\n"
      "    a[0] = 10; a[1] = 20; a[2] = 30; a[3] = 40;\n"
      "    b = a;\n"
      "    result = b[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 30u);
}

TEST(ArrayAssignmentSimulation, NonIntElementWholeArrayCopy) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] a[3];\n"
      "  logic [7:0] b[3];\n"
      "  int result;\n"
      "  initial begin\n"
      "    a[0] = 8'h11; a[1] = 8'h22; a[2] = 8'h33;\n"
      "    b = a;\n"
      "    result = b[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0x22u);
}

TEST(ArrayAssignmentSimulation, DynamicArrayResizesOnAssign) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[] = '{10, 20, 30};\n"
      "  int dst[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    dst = src;\n"
      "    result = dst.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 3u);
}

TEST(ArrayAssignmentSimulation, DynamicArrayCopiesValues) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[] = '{10, 20, 30};\n"
      "  int dst[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    dst = src;\n"
      "    result = dst[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(ArrayAssignmentSimulation, LeftToRightCorrespondence) {
  auto v = RunAndGet(
      "module t;\n"
      "  int a[3];\n"
      "  int b[3];\n"
      "  int result;\n"
      "  initial begin\n"
      "    a[0] = 100; a[1] = 200; a[2] = 300;\n"
      "    b = a;\n"
      "    result = b[0];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 100u);
}

TEST(ArrayAssignmentSimulation, LeftToRightCorrespondenceCrossRangeDirection) {
  auto v = RunAndGet(
      "module t;\n"
      "  int A[7:0];\n"
      "  int B[1:8];\n"
      "  int result;\n"
      "  initial begin\n"
      "    B[1] = 11; B[2] = 22; B[3] = 33; B[4] = 44;\n"
      "    B[5] = 55; B[6] = 66; B[7] = 77; B[8] = 88;\n"
      "    A = B;\n"
      "    result = A[7];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 11u);
}

TEST(ArrayAssignmentSimulation, AssignmentPatternEndToEnd) {
  auto v = RunAndGet(
      "module t;\n"
      "  int a[3];\n"
      "  int result;\n"
      "  initial begin\n"
      "    a = '{5, 10, 15};\n"
      "    result = a[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 15u);
}

TEST(ArrayAssignmentSimulation, SliceLhsTreatedAsSingleAssignment) {
  auto v = RunAndGet(
      "module t;\n"
      "  int a[8];\n"
      "  int b[8];\n"
      "  int result;\n"
      "  initial begin\n"
      "    a[0] = 10; a[1] = 20; a[2] = 30; a[3] = 40;\n"
      "    a[4] = 50; a[5] = 60; a[6] = 70; a[7] = 80;\n"
      "    b[0:3] = a[0:3];\n"
      "    result = b[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 30u);
}

TEST(ArrayAssignmentSimulation, FixedSourceResizesQueueTarget) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[3];\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial begin\n"
      "    src[0] = 100; src[1] = 200; src[2] = 300;\n"
      "    q = src;\n"
      "    result = q.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 3u);
}

TEST(ArrayAssignmentSimulation, FixedSourceResizesDynamicTarget) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[5];\n"
      "  int dst[];\n"
      "  int result;\n"
      "  initial begin\n"
      "    src[0] = 11; src[1] = 22; src[2] = 33; src[3] = 44; src[4] = 55;\n"
      "    dst = src;\n"
      "    result = dst.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 5u);
}

TEST(ArrayAssignmentSimulation, DynamicSourceMatchingFixedSizeCopies) {
  auto v = RunAndGet(
      "module t;\n"
      "  int src[] = '{11, 22, 33};\n"
      "  int dst[3];\n"
      "  int result;\n"
      "  initial begin\n"
      "    dst = src;\n"
      "    result = dst[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 22u);
}

TEST(ArrayAssignmentSimulation, QueueToFixedSizeMismatchRuntimeError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int src[$];\n"
      "  int dst[2];\n"
      "  initial begin\n"
      "    dst[0] = 99;\n"
      "    dst[1] = 99;\n"
      "    src.push_back(10);\n"
      "    src.push_back(20);\n"
      "    src.push_back(30);\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 10, "7.6"));
}

TEST(ArrayAssignmentSimulation, DynamicToFixedSizeMismatchRuntimeError) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int src[] = '{10, 20, 30};\n"
      "  int dst[2];\n"
      "  initial begin\n"
      "    dst[0] = 99;\n"
      "    dst[1] = 99;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 7, "7.6"));

  auto* d0 = f.ctx.FindVariable("dst[0]");
  auto* d1 = f.ctx.FindVariable("dst[1]");
  ASSERT_NE(d0, nullptr);
  ASSERT_NE(d1, nullptr);
  EXPECT_EQ(d0->value.ToUint64(), 99u);
  EXPECT_EQ(d1->value.ToUint64(), 99u);
}

TEST(ArrayAssignmentSimulation, FixedSizeMismatchNames7_6) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int src[] = '{1, 2, 3, 4};\n"
      "  int dst[2];\n"
      "  initial dst = src;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 4, "7.6"));
}

TEST(ArrayAssignmentSimulation,
     WholeArrayCopyGivesDestinationItsOwnElementWords) {
  SimFixture f;
  auto* a0 = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a [0:1];\n"
      "  logic [7:0] b [0:1];\n"
      "  initial begin\n"
      "    a[0] = 8'hA5; a[1] = 8'h5A;\n"
      "    b = a;\n"
      "  end\n"
      "endmodule\n",
      f, "a[0]");
  ASSERT_NE(a0, nullptr);
  auto* b0 = f.ctx.FindVariable("b[0]");
  ASSERT_NE(b0, nullptr);
  ASSERT_NO_FATAL_FAILURE(ExpectOwnWordsCopy(a0->value, b0->value));
}

TEST(ArrayAssignmentSimulation,
     WholeArrayCopyFromQueueGivesDestinationItsOwnElementWords) {
  SimFixture f;
  auto* a0 = RunAndFindVar(
      "module t;\n"
      "  int q[$];\n"
      "  int a [0:1];\n"
      "  initial begin\n"
      "    q.push_back(32'h1234_5678);\n"
      "    q.push_back(32'h0BAD_F00D);\n"
      "    a = q;\n"
      "  end\n"
      "endmodule\n",
      f, "a[0]");
  ASSERT_NE(a0, nullptr);
  auto* q = f.ctx.FindQueue("q");
  ASSERT_NE(q, nullptr);
  ASSERT_EQ(q->elements.size(), 2u);
  ASSERT_NO_FATAL_FAILURE(ExpectOwnWordsCopy(a0->value, q->elements[0]));
}

TEST(ArrayAssignmentSimulation, TypedefElementArrayCopiesBothWays) {
  const char* src =
      "module t;\n"
      "  typedef bit [10:1] uint10;\n"
      "  bit [9:0] A [0:5];\n"
      "  uint10 C [6:1];\n"
      "  int c6, a0;\n"
      "  initial begin\n"
      "    A[0] = 5;\n"
      "    C = A;\n"
      "    c6 = C[6];\n"
      "    C[6] = 9;\n"
      "    A = C;\n"
      "    a0 = A[0];\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "c6"), 5u);
  EXPECT_EQ(RunAndGet(src, "a0"), 9u);
}

TEST(ArrayAssignmentSimulation, FixedArrayPropertyCopiedBetweenObjects) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C; int arr[4]; endclass\n"
      "  C g, h;\n"
      "  initial begin\n"
      "    g = new; h = new;\n"
      "    h.arr[0] = 10; h.arr[1] = 20; h.arr[2] = 30; h.arr[3] = 40;\n"
      "    g.arr = h.arr;\n"
      "    h.arr[1] = 77;\n"
      "    $display(\"%0d %0d %0d %0d %0d\", g.arr[0], g.arr[1], g.arr[2],\n"
      "             g.arr[3], h.arr[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "10 20 30 40 77\n");
}

TEST(ArrayAssignmentSimulation, QueueAndDynamicArrayPropertiesAssignedAcross) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class Q; int q[$]; endclass\n"
      "  class D; int d[]; int e[];\n"
      "    function void keep(); e = d; endfunction\n"
      "  endclass\n"
      "  Q a; D b;\n"
      "  initial begin\n"
      "    a = new; b = new;\n"
      "    a.q.push_back(10); a.q.push_back(20); a.q.push_back(30);\n"
      "    b.d = a.q; b.keep();\n"
      "    a.q.delete();\n"
      "    a.q = b.e;\n"
      "    $display(\"%0d %0d %0d %0d\", b.d.size(), b.d[1], a.q.size(),\n"
      "             a.q[2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "3 20 3 30\n");
}

TEST(ArrayAssignmentSimulation, MultidimensionalArraysCopiedAndComparedWhole) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int a2[2][3], b2[2][3];\n"
      "  int a3[2][3][4], b3[2][3][4];\n"
      "  initial begin\n"
      "    b2[1][2] = 21; b3[1][2][3] = 123; b3[0][0][1] = 4;\n"
      "    a2 = b2; a3 = b3;\n"
      "    $display(\"%0d %0d %0d %0d\", a2[1][2], a3[1][2][3], a2 == b2,\n"
      "             a3 == b3);\n"
      "    a3[0][0][1] = 5;\n"
      "    $display(\"%0d %0d\", a3 == b3, a3 != b3);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "21 123 1 1\n0 1\n");
}

TEST(ArrayAssignmentSimulation, SubarraysAssignedByPosition) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int A[2][3][4], B[2][3][4], C[5][4], R[4];\n"
      "  initial begin\n"
      "    foreach (B[i,j,k]) B[i][j][k] = i*100 + j*10 + k;\n"
      "    foreach (C[i,j]) C[i][j] = 6 + j;\n"
      "    A[0][2] = C[0];\n"
      "    A[1] = B[0];\n"
      "    R = B[1][2];\n"
      "    $display(\"%0d %0d %0d %0d %0d\", A[0][2][0], A[0][2][3],\n"
      "             A[1][1][3], A[1][2][3], R[3]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "6 9 13 23 123\n");
}

TEST(ArrayAssignmentSimulation, DynamicArrayToAFixedSubarray) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int A[2][100:1];\n"
      "  int B[] = new[100];\n"
      "  int C[] = new[8];\n"
      "  initial begin\n"
      "    B[0] = 7; B[99] = 100;\n"
      "    A[1] = B;\n"
      "    A[0][3] = 42;\n"
      "    A[0] = C;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 9, "7.6"));
  auto* left = f.ctx.FindVariable("A[1][100]");
  auto* right = f.ctx.FindVariable("A[1][1]");
  auto* kept = f.ctx.FindVariable("A[0][3]");
  ASSERT_NE(left, nullptr);
  ASSERT_NE(right, nullptr);
  ASSERT_NE(kept, nullptr);
  EXPECT_EQ(left->value.ToUint64(), 7u);
  EXPECT_EQ(right->value.ToUint64(), 100u);
  EXPECT_EQ(kept->value.ToUint64(), 42u);
}

TEST(ArrayAssignmentSimulation, DynamicArrayOfRowsCopiesEveryRow) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int d[][3], e[][3];\n"
      "  initial begin\n"
      "    d = new[2];\n"
      "    d[1][2] = 5;\n"
      "    e = d;\n"
      "    $display(\"%0d %0d %0d %0d\", e.size(), e[0].size(), e[0][0],\n"
      "             e[1][2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 3 0 5\n");
}

TEST(ArrayAssignmentSim, PackedArrayCastToAFixedArrayOfBytes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit [31:0] p = 32'h11223344; typedef byte u_t [4]; "
                       "u_t u;\n"
                       "  initial begin\n"
                       "    u = u_t'(p);\n"
                       "    $display(\"%h %h\", u[0], u[3]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "11 44\n");
}

TEST(ArrayAssignmentSim, PackedArrayCastToADynamicArrayOfBytes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit [31:0] p = 32'h11223344; typedef byte d_t []; "
                       "byte d [];\n"
                       "  initial begin\n"
                       "    d = d_t'(p);\n"
                       "    $display(\"%0d %h %h\", d.size(), d[0], d[3]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4 11 44\n");
}

TEST(ArrayAssignmentSim, SourceConcatenatingSlicesAndItems) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  string d [1:5] = '{\"a\", \"b\", \"c\", \"d\", \"e\"};\n"
                "  string p []; string r [];\n"
                "  int a [4] = '{1, 2, 3, 4}; int q [$]; int f [5];\n"
                "  initial begin\n"
                "    p = {d[1:3], \"hello\", d[4:5]};\n"
                "    q = {a[0:1], 9, a[2:3]}; r = {d[1 +: 2], \"x\"};\n"
                "    f = {a[0:1], 9, a[2:3]};\n"
                "    $display(\"%0d %s %s %s %s %s %s\", p.size(), p[0], p[1], "
                "p[2], p[3], p[4], p[5]);\n"
                "    $display(\"%0d %0d %0d %0d %0d\", q.size(), q[2], q[4], "
                "f[2], f[4]);\n"
                "    $display(\"%0d %s %s %s\", r.size(), r[0], r[1], r[2]);\n"
                "  end\n"
                "endmodule\n",
                f),
            "6 a b c hello d e\n5 9 4 9 4\n3 a b x\n");
}

TEST(ArrayAssignmentSim, ClauseWireArrayExampleCopiesBothWays) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] V1 [10:1]; logic [7:0] V2 [10];\n"
                       "  wire [7:0] W [9:0];\n"
                       "  assign W = V1;\n"
                       "  initial begin\n"
                       "    foreach (V1[i]) V1[i] = 8'(i * 3);\n"
                       "    #10 V2 = W;\n"
                       "    $display(\"%0d %0d %0d %0d\", W[9], W[0], V2[0], "
                       "V2[9]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "30 3 30 3\n");
}

TEST(ArrayAssignmentSim, EqualRangeIntegerAndDeclarationAssignedNetArrays) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  integer V [2] = '{5, 9};\n"
                       "  wire integer W [2];\n"
                       "  assign W = V;\n"
                       "  wire integer D [2] = V;\n"
                       "  initial #1 $display(\"%0d %0d %0d %0d\", W[0], W[1], "
                       "D[0], D[1]);\n"
                       "endmodule\n",
                       f),
            "5 9 5 9\n");
}

TEST(ArrayAssignmentSim, NetArrayFollowsALaterChangeOfItsSource) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] V [3];\n"
                       "  wire [7:0] W [3];\n"
                       "  assign W = V;\n"
                       "  initial begin\n"
                       "    V = '{8'd1, 8'd2, 8'd3};\n"
                       "    #1 $display(\"%0d %0d\", W[0], W[2]);\n"
                       "    V[2] = 8'd7;\n"
                       "    #1 $display(\"%0d %0d\", W[0], W[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 3\n1 7\n");
}

TEST(ArrayAssignmentSim, NetArraySliceAndPatternDrivenByPosition) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] V [4] = '{8'd10, 8'd20, 8'd30, 8'd40};\n"
                       "  wire [7:0] S [4];\n"
                       "  wire [7:0] P [3:1];\n"
                       "  assign S[1:2] = V[2:3];\n"
                       "  assign P = '{8'd4, 8'd5, 8'd6};\n"
                       "  initial #1 $display(\"%h %0d %0d %h %0d %0d %0d\", "
                       "S[0], S[1], S[2], S[3], P[3], P[2], P[1]);\n"
                       "endmodule\n",
                       f),
            "zz 30 40 zz 4 5 6\n");
}

TEST(ArrayAssignmentSim, NetArrayIndexedSlicesFollowTheDeclaredDirection) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] V [4] = '{8'd10, 8'd20, 8'd30, 8'd40};\n"
                       "  wire [7:0] A [0:3];\n"
                       "  wire [7:0] D [3:0];\n"
                       "  assign A[1+:2] = V[2+:2];\n"
                       "  assign D[2-:2] = V[1-:2];\n"
                       "  initial #1 $display(\"%h %0d %0d %h %h %0d %0d %h\", "
                       "A[0], A[1], A[2], A[3], D[3], D[2], D[1], D[0]);\n"
                       "endmodule\n",
                       f),
            "zz 30 40 zz zz 10 20 zz\n");
}

TEST(ArrayAssignmentSim,
     NetArrayDrivenByKeyedDefaultReplicatedAndNestedPatterns) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [7:0] V2 [2] = '{8'd1, 8'd2};\n"
                 "  wire [7:0] K [3:0];\n"
                 "  wire [7:0] R [4];\n"
                 "  wire [7:0] Q [2][2];\n"
                 "  wire [7:0] F [2][2];\n"
                 "  assign K = '{1: 8'd5, default: 8'd7};\n"
                 "  assign R = '{2 {8'd3, 8'd4}};\n"
                 "  assign Q = '{V2, '{8'd5, 8'd6}};\n"
                 "  assign F = '{default: 8'd9};\n"
                 "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d "
                 "%0d %0d %0d %0d %0d\", K[3], K[1], K[0], R[0], R[1], "
                 "R[2], R[3], Q[0][0], Q[0][1], Q[1][0], Q[1][1], "
                 "F[0][0], F[1][1]);\n"
                 "endmodule\n",
                 f),
      "7 5 7 3 4 3 4 1 2 5 6 9 9\n");
}

TEST(ArrayAssignmentSim, NetArrayElementAtAnUnknownIndexIsNotDriven) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  localparam logic [1:0] BAD = 2'bx1;\n"
                       "  wire [7:0] X [2];\n"
                       "  assign X[BAD] = 8'h5;\n"
                       "  assign X[1] = 8'h6;\n"
                       "  initial #1 $display(\"%h %h\", X[0], X[1]);\n"
                       "endmodule\n",
                       f),
            "zz 06\n");
}

constexpr std::string_view kNetArrayDrives =
    "  logic [7:0] V [2] = '{8'h11, 8'h22};\n"
    "  wire [7:0] W [2];\n"
    "  n8_t NW [2];\n"
    "  wire [7:0] E [2];\n"
    "  assign W = V;\n"
    "  assign NW = V;\n"
    "  assign E[1] = V[0];\n"
    "  initial #1 $display(\"%h %h %h %h %h %h\", W[0], W[1], NW[0], NW[1],\n"
    "      E[0], E[1]);\n";

TEST(ArrayAssignmentSim,
     WholeNetArrayDrivenFromAVariableArrayWhereverDeclared) {
  ExpectPrintedInEveryNetBodyPlace("  nettype logic [7:0] n8_t;\n",
                                   kNetArrayDrives, "11 22 11 22 zz 11\n");
}

TEST(ArrayAssignmentSim, FixedArrayOfVariableSizeArraysCopiesEachElement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int q_t [$];\n"
          "  int x [3][$], y [3][$];\n"
          "  int d [2][], e [2][];\n"
          "  int w [2][$][$], v [2][$][$];\n"
          "  int r [1:2][$], s [2:1][$];\n"
          "  q_t tx [2], ty [2];\n"
          "  int z [2][$], qq [$][$], q2 [$][$], dd [][$];\n"
          "  initial begin\n"
          "    x[2].push_back(9); x[2].push_back(8); x[1].push_back(4);\n"
          "    y[0].push_back(5);\n"
          "    y = x;\n"
          "    x[2][0] = 1;\n"
          "    d[1] = new[2]; d[1][1] = 7;\n"
          "    e = d;\n"
          "    d[1][1] = 3;\n"
          "    w[1].push_back('{3, 4});\n"
          "    v = w;\n"
          "    w[1][0][1] = 6;\n"
          "    r[1].push_back(11);\n"
          "    s = r;\n"
          "    tx[1].push_back(12);\n"
          "    ty = tx;\n"
          "    qq.push_back('{21, 22}); qq.push_back('{23});\n"
          "    z = qq;\n"
          "    q2 = x;\n"
          "    dd = x;\n"
          "    x[1][0] = 2;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", y[0].size(), y[1][0], "
          "y[2].size(), y[2][0], y[2][1]);\n"
          "    $display(\"%0d %0d %0d\", e[0].size(), e[1].size(), e[1][1]);\n"
          "    $display(\"%0d %0d %0d\", v[0].size(), v[1].size(), "
          "v[1][0][1]);\n"
          "    $display(\"%0d %0d %0d\", s[1].size(), s[2][0], ty[1][0]);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", z[0][1], z[1][0], "
          "q2.size(), q2[1][0], q2[2][1], dd.size(), dd[1][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0 4 2 9 8\n0 2 7\n0 1 4\n0 11 12\n22 23 3 4 8 3 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSim, ArrayNamedThroughAPackageOrAnInstanceIsCopied) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  int pa [3];\n"
                       "  int pq [$];\n"
                       "endpackage\n"
                       "module u;\n"
                       "  int ua [1:3];\n"
                       "endmodule\n"
                       "module t;\n"
                       "  int a [3], b [3], d [3];\n"
                       "  u inst();\n"
                       "  initial begin\n"
                       "    a = '{4, 5, 6};\n"
                       "    p::pa[0] = 7; inst.ua[3] = 8;\n"
                       "    b = p::pa;\n"
                       "    d = inst.ua;\n"
                       "    $display(\"%0d %0d\", b[0], d[2]);\n"
                       "    p::pa = a; inst.ua = a;\n"
                       "    $display(\"%0d %0d\", p::pa[1], inst.ua[3]);\n"
                       "    inst.ua = p::pa;\n"
                       "    p::pq = inst.ua;\n"
                       "    $display(\"%0d %0d\", inst.ua[1], p::pq[2]);\n"
                       "    inst.ua = '{1, 2, 3};\n"
                       "    $display(\"%0d\", inst.ua[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7 8\n5 6\n4 6\n2\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSim, ClassArrayPropertyTakesAnyArraySource) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  int pa [3];\n"
          "endpackage\n"
          "module t;\n"
          "  class C;\n"
          "    int ca [3];\n"
          "    int cd [];\n"
          "    static int sa [3];\n"
          "    function void w(int v [1:3]); ca = v; endfunction\n"
          "    function void s(int v [4]); ca = v[1:3]; endfunction\n"
          "  endclass\n"
          "  C c;\n"
          "  int a [3], g [1:3], h [4], m [2][3];\n"
          "  initial begin\n"
          "    c = new;\n"
          "    a = '{4, 5, 6}; g = '{9, 8, 7}; h = '{1, 2, 3, 4};\n"
          "    p::pa = '{11, 12, 13};\n"
          "    c.ca = a; $display(\"%0d %0d\", c.ca[0], c.ca[2]);\n"
          "    c.w(g); $display(\"%0d %0d\", c.ca[0], c.ca[2]);\n"
          "    c.ca = h[1:3]; $display(\"%0d %0d\", c.ca[0], c.ca[2]);\n"
          "    c.ca = {3, 2, 1}; $display(\"%0d %0d\", c.ca[0], c.ca[2]);\n"
          "    c.ca = {a[2], a[1], a[0]};\n"
          "    $display(\"%0d %0d\", c.ca[0], c.ca[2]);\n"
          "    c.cd = a; $display(\"%0d %0d\", c.cd.size(), c.cd[1]);\n"
          "    c.cd = {a, 7}; $display(\"%0d %0d\", c.cd.size(), c.cd[3]);\n"
          "    c.s(h); $display(\"%0d %0d\", c.ca[0], c.ca[2]);\n"
          "    c.ca = p::pa; $display(\"%0d %0d\", c.ca[0], c.ca[2]);\n"
          "    C::sa = a; $display(\"%0d %0d\", C::sa[0], C::sa[2]);\n"
          "    m[1] = '{7, 8, 9};\n"
          "    c.ca = m[1]; $display(\"%0d %0d\", c.ca[0], c.ca[2]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "4 6\n9 7\n2 4\n3 1\n6 4\n3 5\n4 7\n2 4\n11 13\n4 6\n7 9\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSim, MultidimensionalClassPropertyIsAWholeArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    int cm [2][2];\n"
                 "    int ce [2][1:0];\n"
                 "    int ca [2];\n"
                 "    int cd [];\n"
                 "    function void show();\n"
                 "      int o [2];\n"
                 "      o = ca;\n"
                 "      $display(\"%0d %0d\", o[0], o[1]);\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  C c, d;\n"
                 "  int m [2][2];\n"
                 "  int e [2][1:0];\n"
                 "  int r [2];\n"
                 "  int q [$];\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    d = new;\n"
                 "    m = '{'{1, 2}, '{3, 4}};\n"
                 "    c.cm = m;\n"
                 "    $display(\"%0d %0d %0d %0d\", c.cm[0][0], c.cm[0][1], "
                 "c.cm[1][0], c.cm[1][1]);\n"
                 "    d.cm = c.cm;\n"
                 "    $display(\"%0d %0d\", d.cm[0][1], d.cm[1][0]);\n"
                 "    c.cm = {m[1], m[0]};\n"
                 "    $display(\"%0d %0d %0d %0d\", c.cm[0][0], c.cm[0][1], "
                 "c.cm[1][0], c.cm[1][1]);\n"
                 "    r = c.cm[0];\n"
                 "    $display(\"%0d %0d\", r[0], r[1]);\n"
                 "    q = c.cm[1];\n"
                 "    $display(\"%0d %0d %0d\", q.size(), q[0], q[1]);\n"
                 "    q = {c.cm[0], 11};\n"
                 "    $display(\"%0d %0d %0d\", q.size(), q[0], q[2]);\n"
                 "    r = '{7, 8};\n"
                 "    c.cm[0] = r;\n"
                 "    $display(\"%0d %0d\", c.cm[0][0], c.cm[0][1]);\n"
                 "    c.cm[1] = {9, 10};\n"
                 "    $display(\"%0d %0d\", c.cm[1][0], c.cm[1][1]);\n"
                 "    c.ce = '{'{5, 6}, '{7, 8}};\n"
                 "    e = c.ce;\n"
                 "    $display(\"%0d %0d %0d %0d\", e[0][1], e[0][0], e[1][1], "
                 "e[1][0]);\n"
                 "    r = c.ce[1];\n"
                 "    $display(\"%0d %0d\", r[0], r[1]);\n"
                 "    c.ce = m;\n"
                 "    $display(\"%0d %0d %0d %0d\", c.ce[0][1], c.ce[0][0], "
                 "c.ce[1][1], c.ce[1][0]);\n"
                 "    c.ca = '{12, 13};\n"
                 "    r = c.ca;\n"
                 "    $display(\"%0d %0d\", r[0], r[1]);\n"
                 "    m[1] = c.ca;\n"
                 "    $display(\"%0d %0d\", m[1][0], m[1][1]);\n"
                 "    c.show();\n"
                 "    c.cd = '{14, 15};\n"
                 "    r = c.cd;\n"
                 "    $display(\"%0d %0d\", r[0], r[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 2 3 4\n2 3\n3 4 1 2\n3 4\n2 1 2\n3 3 11\n7 8\n9 10\n"
      "5 6 7 8\n7 8\n1 2 3 4\n12 13\n12 13\n12 13\n14 15\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSim,
     DynamicClassPropertyOfAnotherSizeLeavesTargetUnchanged) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int cd [];\n"
                       "    int cf [2];\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  int r [2];\n"
                       "  int m [2][2];\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    r = '{1, 2};\n"
                       "    m = '{'{3, 4}, '{5, 6}};\n"
                       "    c.cd = '{7, 8, 9};\n"
                       "    c.cf = '{10, 11};\n"
                       "    r = c.cd;\n"
                       "    m[0] = c.cd;\n"
                       "    c.cf = c.cd;\n"
                       "    c.cf = {c.cd, 12};\n"
                       "    $display(\"%0d %0d %0d %0d %0d %0d\", r[0], r[1], "
                       "m[0][0], m[0][1], c.cf[0], c.cf[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2 3 4 10 11\n");
  for (int line : {15, 16, 17}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "array size mismatch in assignment to fixed-size array", line, "7.6"));
  }
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unpacked array concatenation size mismatch: expected 2 elements, got 4",
      18, "10.10"));
}

TEST(ArrayAssignmentSim, AStructureMemberArrayCopiesWithArraysLeftToRight) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { int a [3]; int m [2][3]; } s_t;\n"
                 "  s_t st, s2;\n"
                 "  int r [3], dn [2:0], r4 [4], r2 [2][3], q [$], d [];\n"
                 "  int dr [][3];\n"
                 "  initial begin\n"
                 "    st.a = '{1, 2, 3};\n"
                 "    r = st.a; dn = st.a; q = st.a; d = st.a;\n"
                 "    $display(\"%p %0d %0d %p %p\", r, dn[2], dn[0], q, "
                 "d);\n"
                 "    st.m = '{'{1, 2, 3}, '{4, 5, 6}};\n"
                 "    r2 = st.m; r = st.m[1]; dr = st.m;\n"
                 "    $display(\"%p %p %0d %0d %0d\", r2, r, dr.size(), "
                 "dr[0][1], dr[1][2]);\n"
                 "    q = '{7, 8, 9}; st.a = q;\n"
                 "    dn = '{10, 11, 12}; st.m[1] = dn;\n"
                 "    r2 = '{'{2, 2, 2}, '{3, 3, 3}}; st.m[0] = r2[1];\n"
                 "    $display(\"%0d %0d %0d %0d %0d\", st.a[0], "
                 "st.a[2], st.m[1][0], st.m[1][2], st.m[0][1]);\n"
                 "    dr[1][0] = 9; st.m = dr; s2.m[1] = st.m[0];\n"
                 "    $display(\"%0d %0d %0d\", st.m[1][0], st.m[0][2], "
                 "s2.m[1][1]);\n"
                 "    r2 = '{'{1, 1, 1}, '{2, 2, 2}}; st.m = r2;\n"
                 "    q = {st.a, 5}; r4 = {5, st.a};\n"
                 "    $display(\"%0d %0d %p %p\", st.m[0][1], st.m[1][2], "
                 "q, r4);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "'{1, 2, 3} 1 3 '{1, 2, 3} '{1, 2, 3}\n"
      "'{'{1, 2, 3}, '{4, 5, 6}} '{4, 5, 6} 2 2 6\n"
      "7 9 10 12 3\n"
      "9 3 2\n"
      "1 2 '{7, 8, 9, 5} '{5, 7, 8, 9}\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSim, AStructureMemberArrayCopiesInEveryPlaceItIsNamed) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int a [3]; } s_t;\n"
                       "  typedef struct { s_t in; int m [2][3]; } o_t;\n"
                       "  class C; s_t s; endclass\n"
                       "  s_t st, sa [2];\n"
                       "  o_t o;\n"
                       "  C c;\n"
                       "  int r [3];\n"
                       "  function automatic void flip();\n"
                       "    int l [3];\n"
                       "    l = st.a;\n"
                       "    st.a = '{l[2], l[1], l[0]};\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    st.a = '{1, 2, 3};\n"
                       "    flip();\n"
                       "    begin\n"
                       "      automatic int li [3] = st.a;\n"
                       "      $display(\"%0d %0d %0d\", st.a[0], li[0], "
                       "li[2]);\n"
                       "    end\n"
                       "    r = '{4, 5, 6};\n"
                       "    sa[1].a = r; r = sa[1].a;\n"
                       "    o.in.a = '{7, 8, 9}; r = o.in.a; o.m[1] = o.in.a;\n"
                       "    $display(\"%0d %0d %0d %0d\", sa[1].a[0], r[0], "
                       "o.m[1][2], o.m[0][0]);\n"
                       "    c = new; c.s.a = '{1, 1, 2}; r = c.s.a;\n"
                       "    $display(\"%0d\", r[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 3 1\n4 7 9 0\n2\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSim, AQueueOfAnotherSizeLeavesAStructureMemberArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int a [3]; int m [2][3]; } s_t;\n"
                       "  s_t st;\n"
                       "  int q [$];\n"
                       "  initial begin\n"
                       "    st.a = '{1, 2, 3};\n"
                       "    st.m[1] = '{4, 5, 6};\n"
                       "    q = '{7, 8};\n"
                       "    st.a = q;\n"
                       "    st.m[1] = q;\n"
                       "    $display(\"%0d %0d %0d\", st.a[0], st.a[2], "
                       "st.m[1][0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 3 4\n");
  for (int line : {9, 10}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "array size mismatch in assignment to fixed-size array", line, "7.6"));
  }
}

TEST(ArrayAssignmentSimulation, QueueElementOfAnotherSizeLeavesTheFixedArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int qq [$][$];\n"
                 "  int a2 [$] = '{1, 2};\n"
                 "  int a3 [$] = '{4, 5, 6};\n"
                 "  int dst [3] = '{7, 8, 9};\n"
                 "  initial begin\n"
                 "    qq.push_back(a2);\n"
                 "    qq.push_back(a3);\n"
                 "    dst = qq[0];\n"
                 "    $display(\"%0d %0d %0d\", dst[0], dst[1], dst[2]);\n"
                 "    dst = qq[1];\n"
                 "    $display(\"%0d %0d %0d\", dst[0], dst[1], dst[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "7 8 9\n4 5 6\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 9, "7.6"));
}

}  // namespace
