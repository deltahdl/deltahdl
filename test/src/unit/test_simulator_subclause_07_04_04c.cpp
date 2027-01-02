#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string RowsRead(std::string_view size) {
  return std::string(size) + " * 1000 + d[1][0] * 100 + d[0][1] * 10 + d[2][1]";
}

std::string Reader(std::string_view name, std::string_view formal) {
  return "  function automatic int " + std::string(name) + "(input " +
         std::string(formal) + ");\n    return " + RowsRead("d.size()") +
         ";\n  endfunction\n";
}

std::string FillQueue() {
  return "    q.push_back('{1, 2}); q.push_back('{3, 4});\n"
         "    q.push_back('{5, 6});\n";
}

std::string FillDynamic() {
  return "    a = new[3];\n"
         "    a[0] = '{1, 2}; a[1] = '{3, 4}; a[2] = '{5, 6};\n";
}

TEST(ArrayTypedefFormalSim, ADynamicFormalOfAnArrayTypedefHoldsEachArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int TI [2];\n"
                       "  int a [][2];\n"
                       "  int r;\n" +
                           Reader("f", "TI d []") + Reader("g", "int d [][2]") +
                           "  task automatic tk(input TI d [], output int o);\n"
                           "    o = " +
                           RowsRead("d.size()") +
                           ";\n"
                           "  endtask\n"
                           "  initial begin\n" +
                           FillDynamic() +
                           "    tk(a, r);\n"
                           "    $display(\"%0d %0d %0d\", f(a), g(a), r);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "3326 3326 3326\n");
}

TEST(ArrayTypedefFormalSim, AQueueFormalOfAnArrayTypedefHoldsEachArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int TI [2];\n"
                 "  int q [$][2];\n" +
                     Reader("f", "TI d [$]") + Reader("g", "int d [$][2]") +
                     "  initial begin\n" + FillQueue() +
                     "    $display(\"%0d %0d\", f(q), g(q));\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "3326 3326\n");
}

TEST(ArrayTypedefFormalSim, ATypedefFromAPackageOrTheUnitShapesTheFormal) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef int UT [2];\n"
                       "package P; typedef int TI [2]; endpackage\n"
                       "module t;\n"
                       "  int a [][2];\n" +
                           Reader("f", "P::TI d []") + Reader("g", "UT d []") +
                           "  initial begin\n" + FillDynamic() +
                           "    $display(\"%0d %0d\", f(a), g(a));\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "3326 3326\n");
}

TEST(ArrayTypedefFormalSim, ASubroutineOutsideTheModuleHoldsEachArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef int UT [2];\n" + Reader("uf", "UT d []") +
                           "package P;\n"
                           "  typedef int PT [2];\n" +
                           Reader("pf", "PT d []") +
                           "endpackage\n"
                           "module t;\n"
                           "  typedef int TI [2];\n"
                           "  class C;\n"
                           "    static function int cf(input TI d []);\n"
                           "      return " +
                           RowsRead("d.size()") +
                           ";\n"
                           "    endfunction\n"
                           "  endclass\n"
                           "  int a [][2];\n"
                           "  initial begin\n" +
                           FillDynamic() +
                           "    $display(\"%0d %0d %0d\", uf(a), P::pf(a), "
                           "C::cf(a));\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "3326 3326 3326\n");
}

TEST(ArrayTypedefFormalSim, AFormalOfQueuesHoldsEachQueue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int Q [$];\n"
                 "  int q [$][$];\n" +
                     Reader("f", "Q d [$]") + Reader("g", "int d [$][$]") +
                     "  initial begin\n" + FillQueue() +
                     "    $display(\"%0d %0d\", g(q), f(q));\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "3326 3326\n");
}

TEST(ArrayTypedefFormalSim, APackageSubroutineTakesAnotherPackagesTypedef) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package Q; typedef int QT [2]; endpackage\n"
                 "package P;\n"
                 "  import Q::*;\n" +
                     Reader("sf", "Q::QT d []") + Reader("wf", "QT d []") +
                     "endpackage\n"
                     "module t;\n"
                     "  int a [][2];\n"
                     "  initial begin\n" +
                     FillDynamic() +
                     "    $display(\"%0d %0d\", P::sf(a), P::wf(a));\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "3326 3326\n");
}

TEST(ArrayTypedefFormalSim, AFixedFormalOfAnArrayTypedefHoldsEachArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int TI [2];\n"
                       "  int a [3][2] = '{'{1, 2}, '{3, 4}, '{5, 6}};\n"
                       "  function automatic int f(input TI d [3]);\n"
                       "    return " +
                           RowsRead("$size(d)") +
                           ";\n"
                           "  endfunction\n"
                           "  function automatic int g(input int d [3][2]);\n"
                           "    return " +
                           RowsRead("$size(d)") +
                           ";\n"
                           "  endfunction\n"
                           "  initial $display(\"%0d %0d\", f(a), g(a));\n"
                           "endmodule\n",
                       f),
            "3326 3326\n");
}

}  // namespace

TEST(FixedArrayOfVariableSizeArraysSim,
     TwoFixedDimensionsBeforeAQueueHoldEachQueue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int x [2][3][$];\n"
          "  int y [2][3][$];\n"
          "  int n;\n"
          "  function automatic int total(int a [2][3][$]);\n"
          "    int s = 0;\n"
          "    foreach (a[i, j, k]) s += a[i][j][k] * (i * 3 + j + 1);\n"
          "    a[0][1].push_back(7);\n"
          "    return s;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    x[1][2].push_back(9); x[1][2].push_back(8);\n"
          "    x[0][1].push_back(4);\n"
          "    x[1][2][1] = 5;\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", x[1][2][0], x[1][2][1],\n"
          "             x[0][1][0], x[1][2].size(), x[0][0].size(),\n"
          "             x[1][1].size());\n"
          "    n = 0;\n"
          "    foreach (x[i, j, k]) n = n * 10 + x[i][j][k];\n"
          "    $display(\"%0d\", n);\n"
          "    $display(\"%p\", x[1][2]);\n"
          "    y = x;\n"
          "    x[1][2].push_back(1);\n"
          "    y[0] = x[1];\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", y[1][2].size(), "
          "y[1][2][1],\n"
          "             y[0][1].size(), y[0][2].size(), y[0][2][2],\n"
          "             x[1][2].size());\n"
          "    n = 5;\n"
          "    y[1] = x[n];\n"
          "    y[n] = x[0];\n"
          "    $display(\"%0d %0d\", y[1][2].size(), y[0][2].size());\n"
          "    n = total(x);\n"
          "    $display(\"%0d %0d\", n, x[0][1].size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "9 5 4 2 0 0\n495\n'{9, 5}\n2 5 0 3 1 3\n0 3\n98 1\n");
}

TEST(FixedArrayOfVariableSizeArraysSim,
     EveryShapeWithFixedDimensionsBeforeAVariableSizeOneHoldsItsElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int q_t [$];\n"
          "  int d [2][3][];\n"
          "  q_t z [2][3];\n"
          "  int r [1:2][3:1][$];\n"
          "  int t3 [2][2][2][$];\n"
          "  int f2 [2][3][$][2];\n"
          "  int w2 [2][3][$][$];\n"
          "  int n;\n"
          "  initial begin\n"
          "    d[1][2] = new[2]; d[1][2][1] = 7;\n"
          "    $display(\"%0d %0d %0d\", d[1][2][1], d[1][2].size(),\n"
          "             d[0][2].size());\n"
          "    z[1][2].push_back(5); z[0][0].push_back(6);\n"
          "    $display(\"%0d %0d %0d\", z[1][2][0], z[0][0][0],\n"
          "             z[1][0].size());\n"
          "    r[2][1].push_back(6); r[1][3].push_back(2);\n"
          "    n = 0;\n"
          "    foreach (r[i, j, k]) n = n * 10 + r[i][j][k];\n"
          "    $display(\"%0d %0d %0d\", r[2][1][0], r[1][3][0], n);\n"
          "    t3[1][0][1].push_back(3);\n"
          "    $display(\"%0d %0d %0d\", t3[1][0][1][0], t3[1][0][1].size(),\n"
          "             t3[0][1][1].size());\n"
          "    f2[1][2].push_back('{1, 2}); f2[1][2].push_back('{3, 4});\n"
          "    $display(\"%0d %0d %0d\", f2[1][2][1][0], f2[1][2][0][1],\n"
          "             f2[1][2].size());\n"
          "    w2[1][2].push_back('{3, 4}); w2[1][2][0].push_back(5);\n"
          "    $display(\"%0d %0d %0d\", w2[1][2][0][2], w2[1][2].size(),\n"
          "             w2[1][2][0].size());\n"
          "    n = 0;\n"
          "    foreach (f2[i, j, k, l]) n = n * 10 + f2[i][j][k][l];\n"
          "    $display(\"%0d\", n);\n"
          "    n = 0;\n"
          "    foreach (w2[i, j, k, l]) n = n * 10 + w2[i][j][k][l];\n"
          "    $display(\"%0d\", n);\n"
          "  end\n"
          "endmodule\n",
          f),
      "7 2 0\n5 6 0\n6 2 26\n3 1 0\n3 2 2\n5 1 3\n1234\n345\n");
}

TEST(FixedArrayOfVariableSizeArraysSim,
     AnUnknownIndexIntoAFixedArrayOfQueuesReadsEmptyAndWritesNothing) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int x [2][3][$];\n"
                       "  int y [2][3][$];\n"
                       "  int t3 [2][2][2][$];\n"
                       "  int fa [2][$];\n"
                       "  integer i;\n"
                       "  initial begin\n"
                       "    x[0][1].push_back(4);\n"
                       "    y[0][1].push_back(9);\n"
                       "    y[1][2].push_back(8);\n"
                       "    t3[1][1][0].push_back(6);\n"
                       "    fa[0].push_back(7);\n"
                       "    i = 'x;\n"
                       "    y[i] = x[0];\n"
                       "    y[1] = x[i];\n"
                       "    t3[i][0] = t3[1][1];\n"
                       "    y[i] = '{'{1}, '{2}, '{3}};\n"
                       "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", "
                       "fa[i].size(), fa[0].size(),\n"
                       "             y[0][1].size(), y[0][1][0], "
                       "y[1][2].size(),\n"
                       "             t3[0][0][0].size(), t3[1][1][0][0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 1 1 9 0 0 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(FixedArrayOfVariableSizeArraysSim, ASubarrayOfQueuesIsCopiedQueueByQueue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int x [2][3][$];\n"
                       "  int y [2][3][$];\n"
                       "  int t3 [2][2][2][$];\n"
                       "  initial begin\n"
                       "    x[0][0].push_back(1);\n"
                       "    x[0][0].push_back(2);\n"
                       "    x[0][2].push_back(5);\n"
                       "    y[1][1].push_back(9);\n"
                       "    t3[1][0][1].push_back(6);\n"
                       "    t3[0][1][0].push_back(4);\n"
                       "    y[1] = x[0];\n"
                       "    t3[0][1] = t3[1][0];\n"
                       "    $display(\"%0d %0d %0d / %0d / %0d %0d\", "
                       "y[1][0].size(), y[1][0][0],\n"
                       "             y[1][0][1], y[1][1].size(), "
                       "y[1][2].size(), y[1][2][0]);\n"
                       "    $display(\"%0d %0d %0d\", t3[0][1][0].size(), "
                       "t3[0][1][1].size(),\n"
                       "             t3[0][1][1][0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 1 2 / 0 / 1 5\n0 1 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(FixedArrayOfVariableSizeArraysSim, ARowOfQueuesAtANegativeIndexIsCopied) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int x [-1:1][2][$];\n"
                       "  int y [2][2][$];\n"
                       "  initial begin\n"
                       "    x[-1][0].push_back(3);\n"
                       "    x[-1][0].push_back(4);\n"
                       "    x[-1][1].push_back(5);\n"
                       "    x[0][1].push_back(6);\n"
                       "    x[1][1].push_back(7);\n"
                       "    y[1][1].push_back(8);\n"
                       "    y[1][1].push_back(9);\n"
                       "    y[1] = x[-1];\n"
                       "    $display(\"%0d %0d %0d / %0d %0d / %0d %0d\", "
                       "y[1][0].size(),\n"
                       "             y[1][0][0], y[1][0][1], y[1][1].size(), "
                       "y[1][1][0],\n"
                       "             y[0][0].size(), y[0][1].size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 3 4 / 1 5 / 0 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(MemberOfAPackedArray, IsReachedThroughAnElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef two [1:0] pair;
module low;
  two [1:0] v;
endmodule
module t;
  class C;
    two [1:0] c;
    function void f(); c[1].a = 1; endfunction
  endclass
  typedef struct { pair m; } holder;
  struct packed { logic a; } [1:0] n;
  pair p;
  pair q[2];
  holder h;
  C o;
  logic l;
  low i();
  if (1) begin : g
    pair z;
    initial z[0].b = 1;
  end
  initial begin
    o = new;
    o.f();
    n[1].a = 1;
    p[0].b = 1;
    q[1][1].a = 1;
    h.m[0].a = 1;
    i.v[1].b = 1;
    l = p[0].b;
    #1 $write("%b %b %b %b ", n[1].a, p[0].b, q[1][1].a, h.m[0].a);
    $display("%b %b %b %b", o.c[1].a, i.v[1].b, g.z[0].b, l);
  end
endmodule
)",
                       f),
            "1 1 1 1 1 1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAPackedArray, IsReachedThroughAnElementWrittenInPlace) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  struct packed { logic a; } [1:0] n;
  typedef struct packed { logic a; } [1:0] arr;
  union packed { logic a; logic b; } [1:0] w;
  arr k;
  arr q[2];
  initial begin
    n[1].a = 1;
    k[1].a = 1;
    q[1][0].a = 1;
    w[0].b = 1;
    $display("%b %b %b %b", n[1].a, k[1].a, q[1][0].a, w[0].a);
  end
endmodule
)",
                       f),
            "1 1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures, GivesAMemberItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef two [1:0] pair;
typedef struct packed { logic a; logic b; } [1:0] arr;
module t;
  struct { pair m; int k; } h;
  struct { arr m; int k; } j;
  struct packed { pair m; logic k; } p;
  struct { pair m[2]; int k; } u;
  initial begin
    h.m = 4'b1001;
    j.m = 4'b1001;
    p.m = 4'b1001;
    u.m[1] = 4'b1001;
    $write("%b%b %b%b ", h.m[1].a, h.m[0].b, j.m[1].a, j.m[0].b);
    $display("%b%b %b%b", p.m[1].a, p.m[0].b, u.m[1][1].a, u.m[1][0].b);
    h.m[1].b = 1;
    j.m[1].b = 1;
    p.m[1].b = 1;
    u.m[1][1].b = 1;
    $display("%b %b %b %b", h.m, j.m, p.m, u.m[1]);
    h.m[0] = 2'b10;
    j.m[0] = 2'b10;
    p.m[0] = 2'b10;
    u.m[1][0] = 2'b10;
    $display("%b %b %b %b", h.m, j.m, p.m, u.m[1]);
  end
endmodule
)",
                       f),
            "11 11 11 11\n1101 1101 1101 1101\n1110 1110 1110 1110\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures, TakesADimensionOfTheMemberOverItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef two [1:0] pair;
module t;
  struct { pair [1:0] m; int k; } h;
  initial begin
    h.m = 8'b10010011;
    h.m[0] = 4'b0001;
    $display("%b %b %b %b", h.m[1], h.m[1][0], h.m[1][1].a, h.m[1][1].b);
    h.m[0][1].a = 1;
    h.m[0][0].a = 1;
    $display("%b", h.m);
    h.m[0][1] = 2'b00;
    h.m[0][0].b = 0;
    $display("%b", h.m);
  end
endmodule
)",
                       f),
            "1001 01 1 0\n10011011\n10010010\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures,
     GivesAMemberOfAHeldStructureItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef two [1:0] pair;
module t;
  typedef struct { pair m; int k; } holder;
  class D;
    holder h;
  endclass
  D d;
  initial begin
    d = new;
    d.h.m = 4'b1001;
    $display("%b %b", d.h.m[1], d.h.m[0].b);
    d.h.m[1].b = 1;
    $display("%b", d.h.m);
    d.h.m[0] = 2'b10;
    $display("%b", d.h.m);
  end
endmodule
)",
                       f),
            "10 1\n1101\n1110\n");
  EXPECT_FALSE(f.diag.HasErrors());
}