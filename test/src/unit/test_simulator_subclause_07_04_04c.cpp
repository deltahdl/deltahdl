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

TEST(TypedefOfAPackedArrayOfStructures, GivesAPropertyItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef two [1:0] pair;
module t;
  class C;
    pair m;
    function void f();
      m[1].b = 1;
    endfunction
  endclass
  C c;
  initial begin
    c = new;
    c.m = 4'b1001;
    $write("%b%b ", c.m[1].a, c.m[0].b);
    c.m[0].a = 1;
    $write("%b ", c.m);
    c.f();
    $write("%b ", c.m);
    c.m[0] = 2'b10;
    $display("%b %0d", c.m, $bits(c.m));
  end
endmodule
)",
                       f),
            "11 1011 1111 1110 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures,
     OfAStructureInPlaceGivesAPropertyItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef struct packed { logic a; logic b; } [1:0] arr;
module t;
  class C;
    arr m;
    function void f();
      m[1].b = 1;
    endfunction
  endclass
  C c;
  initial begin
    c = new;
    c.m = 4'b1001;
    $write("%b%b ", c.m[1].a, c.m[0].b);
    c.m[0].a = 1;
    $write("%b ", c.m);
    c.f();
    $write("%b ", c.m);
    c.m[0] = 2'b10;
    $display("%b %0d", c.m, $bits(c.m));
  end
endmodule
)",
                       f),
            "11 1011 1111 1110 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures, OfTheClassGivesAPropertyItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
module t;
  class C;
    typedef two [1:0] own;
    typedef struct packed { logic a; logic b; } [1:0] arr;
    own m;
    arr n;
    own [1:0] o;
  endclass
  C c;
  initial begin
    c = new;
    c.m = 4'b1001;
    c.n = 4'b1001;
    c.o = 8'b10011001;
    c.m[1].b = 1;
    c.n[1].b = 1;
    c.o[1][1].b = 1;
    $write("%b %b %b ", c.m, c.n, c.o);
    $display("%b %b %b", c.m[1].a, c.n[1].a, c.o[1][1].a);
    c.m[0] = 2'b10;
    c.n[0] = 2'b10;
    c.o[1] = 4'b1001;
    $display("%b %b %b", c.m, c.n, c.o);
  end
endmodule
)",
                       f),
            "1101 1101 11011001 1 1 1\n1110 1110 10011001\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures, FollowsTheParametersOfItsClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
module t;
  class C #(int N = 2);
    typedef two [N-1:0] own;
    typedef struct packed { logic a; logic b; } [N-1:0] arr;
    typedef struct packed { logic [N-1:0] a; logic b; } part;
    typedef part [1:0] parts;
    own m;
    arr n;
    parts q;
    own [1:0] o;
  endclass
  C #(2) c;
  C #(3) d;
  C #(4) e;
  initial begin
    c = new;
    d = new;
    e = new;
    c.m = 4'b1001;
    c.n = 4'b1001;
    d.m = 6'b100101;
    d.n = 6'b100101;
    c.m[1].b = 1;
    c.n[1].b = 1;
    d.m[2].b = 1;
    d.n[2].b = 1;
    $display("%b %b %b %b", c.m, c.n, d.m, d.n);
    c.q = 0;
    c.q[1].a = 2'b11;
    c.q[0].a = 2'b10;
    d.q = 0;
    d.q[1].a = 3'b110;
    d.q[1].b = 1;
    d.q[0].a = 3'b010;
    $display("%0d %b %0d %b", $bits(c.q), c.q, $bits(d.q), d.q);
    e.o = 0;
    e.o[1][3].a = 1;
    $display("%0d %b %0d %b", $bits(c.m), c.m, $bits(e.o), e.o);
  end
endmodule
)",
                       f),
            "1101 1101 110101 110101\n6 110100 8 11010100\n4 1101 16 "
            "1000000000000000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures, OfTheBaseClassKeepsItsNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
module t;
  class B;
    typedef two [1:0] own;
    own m;
  endclass
  class D extends B;
    typedef logic [7:0] two;
    own n;
  endclass
  D d;
  initial begin
    d = new;
    d.m = 4'b1001;
    d.n = 4'b1001;
    d.m[1].b = 1;
    d.n[1].b = 1;
    $display("%b %b %0d", d.m, d.n, $bits(d.n));
  end
endmodule
)",
                       f),
            "1101 1101 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAPackedArray, OfAPropertyWrittenInPlaceIsReadAndWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  class C;
    struct packed { logic a; logic b; } [1:0] m;
  endclass
  C c;
  initial begin
    c = new;
    c.m = 4'b1001;
    c.m[1].b = 1;
    $display("%b %b %b", c.m, c.m[1].a, c.m[0].b);
    c.m[0] = 2'b10;
    $display("%b", c.m);
  end
endmodule
)",
                       f),
            "1101 1 1\n1110\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(MemberOfAPackedArray, OfASpecializationWrittenInPlaceIsReadAndWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  class C #(int N = 2);
    struct packed { logic a; logic b; } [N-1:0] m;
    struct packed { logic [N-2:0] a; logic b; } [N-1:0] n;
  endclass
  C #(3) c;
  initial begin
    c = new;
    c.m = 0;
    c.m[2] = 2'b11;
    c.m[1].b = 1;
    c.n = 0;
    c.n[2].a = 2'b11;
    c.n[1].b = 1;
    $display("%0d %b %0d %b", $bits(c.m), c.m, $bits(c.n), c.n);
  end
endmodule
)",
                       f),
            "6 110100 9 110001000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SpecializationsByAPackedArray, EachArrayOfAStructureIsATypeOfItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef two [1:0] pair;
typedef two [2:0] three;
typedef enum logic { LOW, HIGH } level;
typedef level [1:0] levels;
module t;
  class C #(type T = int);
    static int n;
    static int w = $bits(T);
  endclass
  initial begin
    C #(two)::n = 1;
    C #(pair)::n = 9;
    C #(three)::n = 3;
    C #(two [1:0])::n = 2;
    C #(level)::n = 5;
    C #(levels)::n = 7;
    $write("%0d %0d %0d ", C #(two)::n, C #(pair)::n, C #(three)::n);
    $write("%0d ", C #(two [1:0])::n);
    $display("%0d %0d", C #(level)::n, C #(levels)::n);
    $write("%0d %0d %0d ", C #(two)::w, C #(pair)::w, C #(three)::w);
    $write("%0d ", C #(two [1:0])::w);
    $display("%0d %0d", C #(level)::w, C #(levels)::w);
  end
endmodule
)",
                       f),
            "1 2 3 2 5 7\n2 4 6 4 1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures,
     GivenToATypeParameterGivesAPropertyItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef two [1:0] pair;
module t;
  class C #(type T = int);
    T m;
    T [1:0] n;
  endclass
  class D #(type T = pair);
    T m;
  endclass
  C #(pair) c;
  C #(two [1:0]) d;
  D e;
  C #(two) f;
  initial begin
    c = new;
    d = new;
    e = new;
    f = new;
    c.m = 4'b1001;
    c.m[1].b = 1;
    $display("%b %b %0d", c.m, c.m[1].a, $bits(c.m));
    d.m = 4'b1001;
    d.m[1].b = 1;
    $display("%b %b %0d", d.m, d.m[1].a, $bits(d.m));
    e.m = 4'b1001;
    e.m[1].b = 1;
    $display("%b %b %0d", e.m, e.m[1].a, $bits(e.m));
    f.n = 4'b1001;
    f.n[1].b = 1;
    $display("%b %b %0d", f.n, f.n[1].a, $bits(f.n));
    c.n = 8'b10011001;
    c.n[1][1].b = 1;
    $display("%b %b %0d", c.n, c.n[1][1].a, $bits(c.n));
  end
endmodule
)",
                       f),
            "1101 1 4\n1101 1 4\n1101 1 4\n1101 1 4\n11011001 1 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedefOfAPackedArrayOfStructures,
     ThatIsImportedGivesAPropertyItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct packed { logic a; logic b; } two;
  typedef two [1:0] pair;
  typedef struct packed { logic a; logic b; } [1:0] arr;
endpackage
package q;
  import p::*;
  class K;
    pair m;
    arr n;
  endclass
endpackage
module low(output logic [3:0] m, output logic [3:0] n);
  import p::pair;
  import p::arr;
  class C;
    pair m;
    arr n;
  endclass
  C c;
  initial begin
    c = new;
    c.m = 4'b1001;
    c.n = 4'b1001;
    c.m[1].b = 1;
    c.n[1].b = 1;
    m = c.m;
    n = c.n;
  end
endmodule
module t;
  import p::*;
  class C;
    pair m;
    arr n;
  endclass
  C c;
  q::K k;
  logic [3:0] m, n;
  low l(m, n);
  initial begin
    c = new;
    k = new;
    c.m = 4'b1001;
    c.n = 4'b1001;
    k.m = 4'b1001;
    k.n = 4'b1001;
    c.m[1].b = 1;
    c.n[1].b = 1;
    k.m[1].b = 1;
    k.n[1].b = 1;
    #1 $display("%b %b %b %b %b %b", c.m, c.n, k.m, k.n, m, n);
  end
endmodule
)",
                       f),
            "1101 1101 1101 1101 1101 1101\n");
  EXPECT_FALSE(f.diag.HasErrors());
}
