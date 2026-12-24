#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_array_method_places.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

TEST(ArrayOperationSimulation,
     PackedArrayIsReadWrittenSlicedComparedAndUsedAsAnInteger) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  logic [7:0] A, B;\n"
                       "  int i = 1, j = 2;\n"
                       "  int r;\n"
                       "  initial begin\n"
                       "    B = 8'hA5;\n"
                       "    A = B;\n"
                       "    $display(\"%h\", A);\n"
                       "    A[i] = B[j];\n"
                       "    A[0] = B[1];\n"
                       "    $display(\"%h\", A);\n"
                       "    A[i +: 2] = B[j +: 2];\n"
                       "    $display(\"%h %0d %0d %0d\", A, A == B, A[i +: 2] "
                       "!= B[j +: 2], A[7:4] == B[7:4]);\n"
                       "    A = 8'b11111111;\n"
                       "    r = A + 3;\n"
                       "    $display(\"%0d\", r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "a5\n"
            "a6\n"
            "a2 0 0 1\n"
            "258\n");
}

TEST(ArrayOperationSimulation,
     FixedUnpackedArrayIsReadWrittenSlicedAndCompared) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  int UA [4], UB [4], UC [4];\n"
                       "  int i = 1, j = 2;\n"
                       "  initial begin\n"
                       "    UB = '{1, 2, 3, 4};\n"
                       "    UA = UB;\n"
                       "    UC = UA;\n"
                       "    $display(\"%p %0d %0d\", UA, UA == UB, UC != UB);\n"
                       "    UA[i] = UB[j];\n"
                       "    $display(\"%p\", UA);\n"
                       "    UA[i +: 2] = UB[j +: 2];\n"
                       "    $display(\"%p %0d %0d %0d\", UA, UA == UB, UA[i +: "
                       "2] != UB[j +: 2],\n"
                       "             UA[0 +: 2] == UB[0 +: 2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{1, 2, 3, 4} 1 0\n"
            "'{1, 3, 3, 4}\n"
            "'{1, 3, 4, 4} 0 0 0\n");
}

TEST(ArrayOperationSimulation,
     DynamicArrayQueueAndAssociativeArrayAreReadAndWrittenWholeAndByElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  int DA [], DB [];\n"
                       "  int QA [$], QB [$];\n"
                       "  int AA [string], AB [string];\n"
                       "  int i = 1, j = 2;\n"
                       "  initial begin\n"
                       "    DB = '{5, 6, 7};\n"
                       "    DA = DB;\n"
                       "    DA[i] = DB[j];\n"
                       "    $display(\"%p %p\", DA, DB);\n"
                       "    QB = '{5, 6, 7};\n"
                       "    QA = QB;\n"
                       "    QA[i] = QB[j];\n"
                       "    $display(\"%p %p\", QA, QB);\n"
                       "    AB[\"x\"] = 1;\n"
                       "    AB[\"y\"] = 2;\n"
                       "    AA = AB;\n"
                       "    AA[\"x\"] = AB[\"y\"];\n"
                       "    $display(\"%0d %0d %0d %0d\", AA.num(), AA[\"x\"], "
                       "AB[\"x\"], AA[\"x\"] != AB[\"x\"]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{5, 7, 7} '{5, 6, 7}\n"
            "'{5, 7, 7} '{5, 6, 7}\n"
            "2 2 1 1\n");
}

TEST(ArrayOperationSimulation,
     DISABLED_VariableSizeArraysAreComparedElementByElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  int DA [], DB [];\n"
                       "  int QA [$], QB [$];\n"
                       "  int AA [string], AB [string];\n"
                       "  initial begin\n"
                       "    DA = '{1, 2};\n"
                       "    DB = '{1, 3};\n"
                       "    $display(\"%0d %0d\", DA == DB, DA != DB);\n"
                       "    DB = '{1, 2};\n"
                       "    $display(\"%0d %0d\", DA == DB, DA != DB);\n"
                       "    QA = '{1, 2};\n"
                       "    QB = '{1, 3};\n"
                       "    $display(\"%0d %0d\", QA == QB, QA != QB);\n"
                       "    AA[\"a\"] = 1;\n"
                       "    AB[\"a\"] = 2;\n"
                       "    $display(\"%0d %0d\", AA == AB, AA != AB);\n"
                       "    AB[\"a\"] = 1;\n"
                       "    $display(\"%0d %0d\", AA == AB, AA != AB);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 1\n"
            "1 0\n"
            "0 1\n"
            "0 1\n"
            "1 0\n");
}

TEST(ArrayOperationSimulation,
     ConstantWidthSliceIsWrittenIntoADynamicArrayAndAQueue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  int DA [], DB [];\n"
                       "  int QA [$], QB [$];\n"
                       "  int i = 0;\n"
                       "  initial begin\n"
                       "    DA = '{1, 2, 3};\n"
                       "    DB = '{7, 8, 9};\n"
                       "    DA[0 +: 2] = DB[1 +: 2];\n"
                       "    $display(\"%p\", DA);\n"
                       "    DA[i +: 2] = DB[0 +: 2];\n"
                       "    $display(\"%p\", DA);\n"
                       "    DA[1:2] = DB[0:1];\n"
                       "    $display(\"%p\", DA);\n"
                       "    DA[1 -: 2] = DB[2 -: 2];\n"
                       "    $display(\"%p\", DA);\n"
                       "    QA = '{1, 2, 3};\n"
                       "    QB = '{7, 8, 9};\n"
                       "    QA[0 +: 2] = QB[1 +: 2];\n"
                       "    $display(\"%p\", QA);\n"
                       "    QA[1:2] = QB[0:1];\n"
                       "    $display(\"%p\", QA);\n"
                       "    QA[2 -: 2] = QB[2 -: 2];\n"
                       "    $display(\"%p\", QA);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{8, 9, 3}\n"
            "'{7, 8, 3}\n"
            "'{7, 7, 8}\n"
            "'{8, 9, 8}\n"
            "'{8, 9, 3}\n"
            "'{8, 7, 8}\n"
            "'{8, 8, 9}\n");
}

TEST(ArrayOperationSimulation,
     PatternAndConcatenationAreWrittenIntoASliceOfADynamicArrayAndAQueue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  int d [];\n"
                       "  int q [$];\n"
                       "  initial begin\n"
                       "    d = new[4];\n"
                       "    d[1:2] = '{5, 6};\n"
                       "    $display(\"%p\", d);\n"
                       "    d[2 +: 2] = {7, 8};\n"
                       "    $display(\"%p\", d);\n"
                       "    q = '{1, 2, 3, 4};\n"
                       "    q[0:1] = '{5, 6};\n"
                       "    $display(\"%p\", q);\n"
                       "    q[3 -: 2] = {7, 8};\n"
                       "    $display(\"%p\", q);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{0, 5, 6, 0}\n"
            "'{0, 5, 7, 8}\n"
            "'{5, 6, 3, 4}\n"
            "'{5, 6, 7, 8}\n");
}

TEST(ArrayOperationSimulation,
     ASliceOfAQueueGivenAnArrayOfAnotherSizeIsReported) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int QA [$] = '{1, 2, 3};\n"
      "  int DB [] = '{7, 8, 9};\n"
      "  initial QA[0:1] = DB;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array size mismatch in assignment to a slice", 4,
                            "7.6"));
}

TEST(ArrayOperationSimulation, ElementsOfASignedUnpackedArrayReadSigned) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit signed [7:0] su [2];\n"
                       "  logic signed [3:0] sm [2][2];\n"
                       "  bit signed [7:0] sd [];\n"
                       "  bit signed [7:0] sq [$];\n"
                       "  bit [7:0] uu [2];\n"
                       "  int r;\n"
                       "  initial begin\n"
                       "    su[0] = 8'hFF;\n"
                       "    uu[0] = 8'hFF;\n"
                       "    r = su[0];\n"
                       "    $display(\"%0d\", r);\n"
                       "    r = uu[0];\n"
                       "    $display(\"%0d\", r);\n"
                       "    sm[1][0] = 4'b1000;\n"
                       "    $display(\"%0d\", sm[1][0] < 0);\n"
                       "    sd = new[1];\n"
                       "    sd[0] = 8'hFF;\n"
                       "    sq.push_back(8'hFF);\n"
                       "    r = sd[0];\n"
                       "    $display(\"%0d\", r);\n"
                       "    r = sq[0];\n"
                       "    $display(\"%0d\", r);\n"
                       "    r = su[0][3:0];\n"
                       "    $display(\"%0d\", r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "-1\n"
            "255\n"
            "1\n"
            "-1\n"
            "-1\n"
            "15\n");
}

TEST(ArrayOperationSimulation, ASliceOfAnArrayOfQueuesIsReadWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int q1 [$] = '{1, 2};\n"
          "  int q2 [$] = '{3};\n"
          "  int a [3][$] = {q1, q2, q1};\n"
          "  int ad [3:1][$] = {q2, q1, q2};\n"
          "  int x [2][2][$] = {a[0:1], a[1:2]};\n"
          "  int m [3][2][$] = {a[0:1], a[1:2], a[0:1]};\n"
          "  int y [2][2][$];\n"
          "  int qq [$][$];\n"
          "  int dd [][];\n"
          "  int s [2][$];\n"
          "  int t2 [2][$];\n"
          "  int i = 1;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d\", x[0][1][0], x[1][1][1], "
          "x[1][0].size());\n"
          "    qq = {a[1:2], q2};\n"
          "    $display(\"%0d %0d %0d\", qq.size(), qq[1][1], qq[2][0]);\n"
          "    qq = a[1:2];\n"
          "    dd = a[i+:2];\n"
          "    $display(\"%0d %0d %0d %0d\", qq.size(), qq[1][1], dd.size(),\n"
          "             dd[0][0]);\n"
          "    s = a[0:1];\n"
          "    t2 = ad[2:1];\n"
          "    $display(\"%0d %0d %0d %0d\", s[1][0], s[0].size(), t2[0][1],\n"
          "             t2[1][0]);\n"
          "    s = x[1];\n"
          "    qq = x[0];\n"
          "    $display(\"%0d %0d %0d %0d\", s[0][0], s[1].size(), qq.size(),\n"
          "             qq[1][0]);\n"
          "    qq = {q2, q1, q1};\n"
          "    qq = qq[1:2];\n"
          "    s = qq[0:1];\n"
          "    $display(\"%0d %0d %0d\", qq.size(), qq[1][1], s[1][1]);\n"
          "    y = m[1:2];\n"
          "    $display(\"%0d %0d %0d\", y[0][1][1], y[1][1][0], "
          "y[1][0].size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "3 2 1\n3 2 3\n2 2 2 3\n3 2 2 3\n3 2 2 3\n2 2 2\n2 3 2\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayOperationSimulation, ASliceOfAnArrayOfQueuesIsWrittenWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int q1 [$] = '{1, 2};\n"
          "  int q2 [$] = '{3};\n"
          "  int a [3][$] = {q1, q2, q1};\n"
          "  int s [2][$] = {q2, q2};\n"
          "  int x [2][3][$];\n"
          "  int qq [$][$] = {q1, q2};\n"
          "  initial begin\n"
          "    a[1:2] = s;\n"
          "    $display(\"%0d %0d %0d\", a[1][0], a[2].size(), a[0][1]);\n"
          "    a[1:2] = a[0:1];\n"
          "    $display(\"%0d %0d %0d\", a[1][1], a[2][0], a[2].size());\n"
          "    a[0:1] = {q2, q1};\n"
          "    a[1:2] = '{'{4}, '{5, 9}};\n"
          "    $display(\"%0d %0d %0d\", a[0][0], a[1][0], a[2][1]);\n"
          "    x[1][1:2] = s;\n"
          "    $display(\"%0d %0d %0d\", x[1][2][0], x[1][1].size(),\n"
          "             x[1][0].size());\n"
          "    x[0][0:1] = qq;\n"
          "    x[1] = a;\n"
          "    $display(\"%0d %0d %0d %0d\", x[0][0][1], x[0][1][0], "
          "x[1][2][1],\n"
          "             x[1][0][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "3 1 2\n2 3 1\n3 4 9\n3 1 0\n2 3 9 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayOperationSimulation,
     AQueueSliceOfTheWrongSizeLeavesAFixedArrayOfQueuesAndIsReported) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int q1 [$] = '{1, 2};\n"
                       "  int qq [$][$] = {q1, q1, q1};\n"
                       "  int s [2][$];\n"
                       "  initial begin\n"
                       "    s = qq[0:2];\n"
                       "    $display(\"%0d %0d\", s[0].size(), s[1].size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 6, "7.6"));
}

TEST(ArrayOperationSimulation, ASliceTakesTheElementsOfAWholeArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  int pa [3] = '{11, 12, 13};\n"
                 "endpackage\n"
                 "module t;\n"
                 "  class C;\n"
                 "    int ca [3] = '{21, 22, 23};\n"
                 "  endclass\n"
                 "  C c;\n"
                 "  int r [3];\n"
                 "  int a [6];\n"
                 "  int b [6];\n"
                 "  int e [5:0];\n"
                 "  int d [];\n"
                 "  int q [$];\n"
                 "  string sa [2];\n"
                 "  string sb [3];\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    r[0] = 1; r[1] = 2; r[2] = 3;\n"
                 "    d = new[3];\n"
                 "    d[0] = 4; d[2] = 6;\n"
                 "    q.push_back(7); q.push_back(8); q.push_back(9);\n"
                 "    sa[0] = \"x\"; sa[1] = \"yz\";\n"
                 "    a[1:3] = r;\n"
                 "    b[0:2] = d;\n"
                 "    b[3:5] = q;\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", a[0], "
                 "a[1], a[3], b[0], b[1], b[2], b[3], b[5]);\n"
                 "    a[2+:3] = p::pa;\n"
                 "    e[4:2] = c.ca;\n"
                 "    sb[1:2] = sa;\n"
                 "    $display(\"%0d %0d %0d %0d %s %s %0d\", a[2], a[4], "
                 "e[4], e[2], sb[1], sb[2], sb[0].len());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 1 3 4 0 6 7 9\n11 13 21 23 x yz 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayOperationSimulation, AnArrayOfAnotherSizeLeavesASliceAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int ca [3] = '{1, 2, 3};\n"
                       "    int cd [];\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  int a [4];\n"
                       "  int d [];\n"
                       "  int q [$];\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    c.cd = new[3];\n"
                       "    c.cd[0] = 7;\n"
                       "    a[1] = 5;\n"
                       "    d = new[3];\n"
                       "    q.push_back(7);\n"
                       "    a[1:2] = d;\n"
                       "    a[1:2] = q;\n"
                       "    a[1:2] = c.cd;\n"
                       "    a[1:2] = c.ca;\n"
                       "    $display(\"%0d %0d\", a[1], a[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 0\n");
  for (int line = 17; line <= 20; ++line) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "array size mismatch in assignment to fixed-size array", line, "7.6"))
        << line;
  }
}

TEST(ArrayOperationSimulation,
     APatternOrConcatenationFillsASliceInLeftToRightOrder) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int c [4] = '{1, 2, 3, 4};\n"
          "  int a [0:3] = '{1, 2, 3, 4};\n"
          "  int d [3:0] = '{1, 2, 3, 4};\n"
          "  int p [4] = '{1, 2, 3, 4};\n"
          "  int h [4] = '{1, 2, 3, 4};\n"
          "  int n [4] = '{1, 2, 3, 4};\n"
          "  int m [4][2] = '{'{1, 2}, '{3, 4}, '{5, 6}, '{7, 8}};\n"
          "  int u [4] = '{1, 2, 3, 4};\n"
          "  int v [4] = '{1, 2, 3, 4};\n"
          "  int w [4] = '{1, 2, 3, 4};\n"
          "  int s [2] = '{5, 6};\n"
          "  initial begin\n"
          "    c[2:3] = '{7, 8};\n"
          "    a[1 +: 2] = '{7, 8};\n"
          "    d[2:1] = '{7, 8};\n"
          "    p[2 -: 2] = '{7, 8};\n"
          "    h[1:2] = '{default: 9};\n"
          "    n[0:1] <= '{n[1], n[0]};\n"
          "    m[1:2] = '{'{9, 10}, '{11, 12}};\n"
          "    u[1:2] = {7, 8};\n"
          "    v[0:1] = {s};\n"
          "    w[1:2] = {w[2], w[1]};\n"
          "    #1;\n"
          "    $display(\"%0d %0d %0d %0d / %0d %0d %0d %0d / %0d %0d %0d "
          "%0d\",\n"
          "             c[0], c[1], c[2], c[3], a[0], a[1], a[2], a[3],\n"
          "             d[3], d[2], d[1], d[0]);\n"
          "    $display(\"%0d %0d %0d %0d / %0d %0d %0d %0d\",\n"
          "             p[0], p[1], p[2], p[3], h[0], h[1], h[2], h[3]);\n"
          "    $display(\"%0d %0d %0d %0d / %0d %0d %0d %0d %0d %0d\",\n"
          "             n[0], n[1], n[2], n[3], m[0][1], m[1][0], m[1][1],\n"
          "             m[2][0], m[2][1], m[3][0]);\n"
          "    $display(\"%0d %0d %0d %0d / %0d %0d %0d %0d / %0d %0d %0d "
          "%0d\",\n"
          "             u[0], u[1], u[2], u[3], v[0], v[1], v[2], v[3],\n"
          "             w[0], w[1], w[2], w[3]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 2 7 8 / 1 7 8 4 / 1 7 8 4\n"
      "1 7 8 4 / 1 9 9 4\n"
      "2 1 3 4 / 2 9 10 11 12 7\n"
      "1 7 8 4 / 5 6 3 4 / 1 3 2 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayOperationSimulation, ASliceTakesAPatternWhateverItsElementType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct { int x; int y; } st_t;\n"
          "module t;\n"
          "  string sa [3] = '{\"a\", \"b\", \"c\"};\n"
          "  real ra [3] = '{1.5, 2.5, 3.5};\n"
          "  st_t sb [3] = '{'{1, 2}, '{3, 4}, '{5, 6}};\n"
          "  logic [3:0] la [0:3] = '{4'h0, 4'h0, 4'h0, 4'h0};\n"
          "  function automatic int lf();\n"
          "    int l [4] = '{1, 2, 3, 4};\n"
          "    l[1:2] = '{7, 8};\n"
          "    return l[1] * 10 + l[2];\n"
          "  endfunction\n"
          "  initial begin\n"
          "    sa[1:2] = '{\"x\", \"y\"};\n"
          "    ra[0:1] = '{4.25, 5.75};\n"
          "    sb[1:2] = '{'{7, 8}, '{9, 10}};\n"
          "    la[1:2] = '{4'h3, 4'h4};\n"
          "    $display(\"%s %s %s / %0.2f %0.2f %0.2f\", sa[0], sa[1], "
          "sa[2],\n"
          "             ra[0], ra[1], ra[2]);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d / %0d %0d %0d %0d / %0d\",\n"
          "             sb[0].x, sb[0].y, sb[1].x, sb[1].y, sb[2].x, sb[2].y,\n"
          "             la[0], la[1], la[2], la[3], lf());\n"
          "  end\n"
          "endmodule\n",
          f),
      "a x y / 4.25 5.75 3.50\n1 2 7 8 9 10 / 0 3 4 0 / 78\n");
  EXPECT_FALSE(f.has_errors);
}

std::string RunFormalReads(std::string_view type, SimFixture& f) {
  constexpr std::string_view kDesign =
      "module t;\n"
      "  TYPE fixed [2] = '{-1, 2}, grid [2][2] = '{'{1, 2}, '{-1, 4}};\n"
      "  TYPE dyn [] = '{-1, 2}, q [$] = '{-1, 2}, rows [$][2];\n"
      "  TYPE cols [][2] = '{'{1, 2}, '{-1, 4}};\n"
      "  TYPE filled [2];\n"
      "  longint wide;\n"
      "  byte m = -1, n = -1;\n"
      "  int r;\n"
      "  function automatic void one(TYPE a [2]);\n"
      "    wide = a[0];\n"
      "    r = (m + n) + a[1];\n"
      "    $display(\"%0d %0d %0d\", a[0] < 0, wide, r);\n"
      "  endfunction\n"
      "  function automatic void two(TYPE a [2][2]);\n"
      "    wide = a[1][0];\n"
      "    r = (m + n) + a[0][1];\n"
      "    $display(\"%0d %0d %0d\", a[1][0] < 0, wide, r);\n"
      "  endfunction\n"
      "  function automatic void back(output TYPE o [2], inout TYPE b [2]);\n"
      "    o[0] = -1;\n"
      "    wide = o[0];\n"
      "    $display(\"%0d %0d %0d\", o[0] < 0, wide, b[0] < 0);\n"
      "  endfunction\n"
      "  initial begin\n"
      "    rows.push_back('{1, 2});\n"
      "    rows.push_back('{-1, 4});\n"
      "    one(fixed); one(dyn); one(q);\n"
      "    two(grid); two(rows); two(cols);\n"
      "    back(filled, fixed);\n"
      "  end\n"
      "endmodule\n";
  return RunCapture(EveryMarkReplaced(std::string(kDesign), "TYPE", type), f);
}

std::string SixLines(std::string_view line) {
  std::string lines;
  for (int i = 0; i < 6; ++i) lines += line;
  return lines;
}

TEST(ArrayOperationSimulation, AnElementOfASignedFixedFormalReadsSigned) {
  for (const std::string_view kType : {"byte", "shortint", "int", "integer",
                                       "longint", "logic signed [7:0]"}) {
    SimFixture f;
    EXPECT_EQ(RunFormalReads(kType, f), SixLines("1 -1 0\n") + "1 -1 1\n")
        << kType;
    EXPECT_FALSE(f.diag.HasErrors()) << kType;
  }
}

TEST(ArrayOperationSimulation, AnElementOfAnUnsignedFixedFormalReadsUnsigned) {
  for (const std::string_view kType : {"byte unsigned", "logic [7:0]"}) {
    SimFixture f;
    EXPECT_EQ(RunFormalReads(kType, f), SixLines("0 255 512\n") + "0 255 0\n")
        << kType;
    EXPECT_FALSE(f.diag.HasErrors()) << kType;
  }
}

TEST(ArrayOperationSimulation, AnElementOfAClassesArrayParameterHasItsSign) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "class C #(parameter byte P [2] = '{-1, 2},\n"
                "          parameter byte unsigned U [2] = '{255, 2});\n"
                "  function void show();\n"
                "    int p = P[0], u = U[0];\n"
                "    $display(\"%0d %0d %0d %0d\", P[0] < 0, p, U[0] < 0, u);\n"
                "  endfunction\n"
                "endclass\n"
                "module t;\n"
                "  C h = new;\n"
                "  initial h.show();\n"
                "endmodule\n",
                f),
            "1 -1 0 255\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayOperationSimulation, AFixedFormalOfStringsOrRealsKeepsItsType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  string s [2] = '{\"wxyz\", \"c\"}, sq [$] = '{\"wxyz\", \"c\"};\n"
          "  real r [2] = '{1.5, 2.5}, rq [$] = '{1.5, 2.5};\n"
          "  function automatic void show(string a [2], real b [2]);\n"
          "    $display(\"%b %0.1f %0.1f\", (1 ? \"b\" : a[0]) < \"abc\", (1 ? "
          "5 : b[0]) / 2,\n"
          "             b[1]);\n"
          "  endfunction\n"
          "  initial begin\n"
          "    show(s, r);\n"
          "    show(sq, rq);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0 2.5 2.5\n0 2.5 2.5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
