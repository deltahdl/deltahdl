#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(DynamicArrayNewSimulation,
     NewSizesADynamicArrayOfFixedArraysInAFixedArray) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int a[3][][5];\n"
      "  initial begin\n"
      "    a[2] = new[4];\n"
      "    a[2][1][3] = 7;\n"
      "    $display(\"%0d %0d %0d %0d\", a[2][1][3], $size(a), a[2].size(),\n"
      "             a[0].size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "7 3 4 0\n");
}

TEST(DynamicArrayNewSimulation, NewSizesAMultiDimFixedElementOfAFixedArray) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int b[2][][2][3:1];\n"
      "  initial begin\n"
      "    b[1] = new[2];\n"
      "    b[1][1][0][1] = 9;\n"
      "    b[1][1][1][3] = 4;\n"
      "    $display(\"%0d %0d %0d %0d\", b[1][1][0][1], b[1][1][1][3],\n"
      "             b[1][1][0][2], b[1].size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "9 4 0 2\n");
}

TEST(DynamicArrayNewSimulation, NewSizesEachElementOfAnArrayOfDynamicArrays) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  int d[][];\n"
      "  int fx[2][];\n"
      "  initial begin\n"
      "    int l[][];\n"
      "    d = new[3]; d[1] = new[2]; d[2] = new[5]; d[1][1] = 9;\n"
      "    fx[1] = new[3]; fx[1][2] = 6;\n"
      "    l = new[2]; l[0] = new[4]; l[0][3] = 8;\n"
      "    $display(\"%0d %0d %0d %0d %0d\", d.size(), d[0].size(), "
      "d[1].size(),\n"
      "             d[2].size(), d[1][1]);\n"
      "    $display(\"%0d %0d %0d %0d %0d\", fx[0].size(), fx[1].size(), "
      "fx[1][2],\n"
      "             l[0].size(), l[0][3]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "3 0 2 5 9\n0 3 6 4 8\n");
}

TEST(DynamicArrayNewSimulation, UnsignedSizeWithTopBitSetIsNotNegative) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class C; int d[]; endclass\n"
      "  bit [3:0] n = 4'd8;\n"
      "  int a[] = new[4'd8];\n"
      "  int b[];\n"
      "  C c;\n"
      "  initial begin\n"
      "    b = new[n];\n"
      "    c = new;\n"
      "    c.d = new[n];\n"
      "    $display(\"%0d %0d %0d\", a.size(), b.size(), c.d.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "8 8 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     ClauseArr1AndArr2DeclarationsSizeTheOuterArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int arr1 [][2][3] = new [4]; int arr2 [][] = new [4];\n"
                 "  initial $display(\"%0d %0d %0d %0d\", arr1.size(), "
                 "arr1[3][1][2], arr2.size(), arr2[0].size());\n"
                 "endmodule\n",
                 f),
      "4 0 4 0\n");
}

TEST(DynamicArrayNewSimulation,
     DISABLED_NewThroughAnUncreatedElementCreatesNothing) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int arr [2][][];\n"
                       "  initial begin\n"
                       "    arr[0] = new [4]; arr[0][0] = new [2];\n"
                       "    arr[1][0] = new [2];\n"
                       "    $display(\"%0d %0d %0d\", arr[1].size(), "
                       "arr[0].size(), arr[0][0].size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 4 2\n");
}

TEST(DynamicArrayNewSimulation, SizeIsEvaluatedBeforeTheInitializer) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  string log; int n = 2; int src [3] = '{4, 5, 6};\n"
                 "  function automatic int f(); log = {log, \"f\"}; return n; "
                 "endfunction\n"
                 "  typedef int a3_t [3];\n"
                 "  function automatic a3_t g();\n"
                 "    log = {log, \"g\"}; n = 3; return src;\n"
                 "  endfunction\n"
                 "  int d [];\n"
                 "  initial begin\n"
                 "    d = new[f()](g());\n"
                 "    $display(\"%s %0d\", log, d.size());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "fg 2\n");
}

TEST(DynamicArrayNewSimulation, DeclarationSizeFromAFunctionCall) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string log; int src [3] = '{4, 5, 6};\n"
                       "  function automatic int f(); log = {log, \"f\"}; "
                       "return 2; endfunction\n"
                       "  int d [] = new[f()](src);\n"
                       "  initial #1 $display(\"%s %0d %0d\", log, d.size(), "
                       "d[1]);\n"
                       "endmodule\n",
                       f),
            "f 2 5\n");
}

TEST(DynamicArrayNewSimulation,
     InitializerFromAFunctionCallOrADeclarationPattern) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int src [3] = '{4, 5, 6};\n"
                 "  typedef int a3_t [3];\n"
                 "  function automatic a3_t g(); return src; endfunction\n"
                 "  int p [] = new[2]('{7, 8, 9});\n"
                 "  int d [];\n"
                 "  initial begin\n"
                 "    d = new[2](g());\n"
                 "    $display(\"%0d %0d %0d %0d\", d[1], d.size(), p[1], "
                 "p.size());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5 2 8 2\n");
}

TEST(DynamicArrayNewSimulation,
     NewWithoutAnInitializerDiscardsEarlierElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int d []; logic [7:0] l [];\n"
                       "  initial begin\n"
                       "    d = new[3]; d[0] = 5; d[2] = 7; d = new[3];\n"
                       "    $display(\"%0d %0d\", d[0], d[2]);\n"
                       "    d[1] = 4; d = new[5];\n"
                       "    $display(\"%0d %0d %0d\", d[1], d[4], d.size());\n"
                       "    l = new[2]; l[1] = 1; l = new[4];\n"
                       "    $display(\"%b %b %b\", l[0], l[1], l[3]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0\n0 0 5\nxxxxxxxx xxxxxxxx xxxxxxxx\n");
}

TEST(DynamicArrayNewSimulation, RefToAnElementOutdatedByNewWritesNothing) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int d [];\n"
                       "  task automatic tk(ref int r); d = new[3]; r = 9; "
                       "endtask\n"
                       "  initial begin\n"
                       "    d = new[3]; d[1] = 4; tk(d[1]);\n"
                       "    $display(\"%0d %0d\", d[1], d.size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 3\n");
}

TEST(DynamicArrayNewSimulation,
     AClassPropertyDeclaredWithNewHoldsDefaultElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class E; int v = 5; endclass\n"
          "  class C;\n"
          "    int a [] = new[2];\n"
          "    logic [3:0] x [] = new[2];\n"
          "    string s [] = new[2];\n"
          "    E e [] = new[2];\n"
          "  endclass\n"
          "  C c = new;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d %0d\", c.a.size(), c.x.size(), "
          "c.s.size(),\n"
          "             c.e.size());\n"
          "    $display(\"%0d %b %0d %0d\", c.a[1], c.x[1], c.s[1] == \"\",\n"
          "             c.e[1] == null);\n"
          "    c.a[1] = 7; c.x[0] = 4'b1010; c.s[1] = \"hi\"; c.e[1] = new;\n"
          "    $display(\"%0d %0d %b %b\", c.a[0], c.a[1], c.x[0], c.x[1]);\n"
          "    $display(\"%s %0d %0d\", c.s[1], c.e[1].v, c.e[0] == null);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 2 2 2\n0 xxxx 1 1\n0 7 1010 xxxx\nhi 5 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation,
     AClassPropertyDeclaredWithNewCopiesItsInitializer) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int src [3] = '{4, 5, 6};\n"
          "  class C;\n"
          "    int b [3] = '{1, 2, 3};\n"
          "    int cut [] = new[2](b);\n"
          "    int pad [] = new[4](cut);\n"
          "    int top [] = new[3](src);\n"
          "  endclass\n"
          "  C c;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    $display(\"%0d %0d %0d\", c.cut.size(), c.cut[0], c.cut[1]);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", c.pad.size(), c.pad[0], "
          "c.pad[1],\n"
          "             c.pad[2], c.pad[3]);\n"
          "    $display(\"%0d %0d %0d %0d\", c.top.size(), c.top[0], "
          "c.top[1],\n"
          "             c.top[2]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 1 2\n4 1 2 0 0\n3 4 5 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation,
     AClassPropertyDeclaredWithNewIsSizedByItsClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class P #(int N = 2); int a [] = new[N]; endclass\n"
                       "  class D; int n = 3; int a [] = new[n + 1]; endclass\n"
                       "  P p = new;\n"
                       "  P #(5) q = new;\n"
                       "  D d = new;\n"
                       "  initial $display(\"%0d %0d %0d\", p.a.size(), "
                       "q.a.size(), d.a.size());\n"
                       "endmodule\n",
                       f),
            "2 5 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation, AClassPropertyDeclaredWithNewOfZeroIsEmpty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    int b [2] = '{1, 2};\n"
                 "    int z [] = new[0];\n"
                 "    int y [] = new[0](b);\n"
                 "  endclass\n"
                 "  C c = new;\n"
                 "  initial $display(\"%0d %0d\", c.z.size(), c.y.size());\n"
                 "endmodule\n",
                 f),
      "0 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation, AClassPropertyOfANegativeSizeIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  class C;\n"
      "    int n [] = new[-1];\n"
      "  endclass\n"
      "  C c = new;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "dynamic array new[] size is negative", 3,
                            "7.5.1"));
}

TEST(DynamicArrayNewSimulation, AStaticClassPropertyDeclaredWithNewIsSized) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    static int b [2] = '{8, 9};\n"
                       "    static int s [] = new[3];\n"
                       "    static int u [] = new[3](b);\n"
                       "  endclass\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d\", C::s.size(), C::s[2]);\n"
                       "    $display(\"%0d %0d %0d %0d\", C::u.size(), "
                       "C::u[0], C::u[1], C::u[2]);\n"
                       "    C::s[2] = 6;\n"
                       "    $display(\"%0d %0d\", C::s[1], C::s[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 0\n3 8 9 0\n0 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation, ABaseClassPropertyDeclaredWithNewIsSized) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class B; int a [] = new[2]; int k [] = new[1]; endclass\n"
                 "  class D extends B;\n"
                 "    int a [] = new[3];\n"
                 "    function int up(); return super.a.size(); endfunction\n"
                 "  endclass\n"
                 "  D d = new;\n"
                 "  initial $display(\"%0d %0d %0d\", d.a.size(), d.up(), "
                 "d.k.size());\n"
                 "endmodule\n",
                 f),
      "3 2 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation,
     NewAssignedToAClassPropertyCopiesAModulesArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int src [3] = '{4, 5, 6};\n"
                 "  int q [$] = {7, 8};\n"
                 "  class C; int a []; endclass\n"
                 "  C c = new;\n"
                 "  initial begin\n"
                 "    c.a = new[2](src);\n"
                 "    $display(\"%0d %0d %0d\", c.a.size(), c.a[0], c.a[1]);\n"
                 "    c.a = new[3](q);\n"
                 "    $display(\"%0d %0d %0d %0d\", c.a.size(), c.a[0], "
                 "c.a[1], c.a[2]);\n"
                 "    c.a = new[4](c.a);\n"
                 "    $display(\"%0d %0d %0d %0d\", c.a.size(), c.a[0], "
                 "c.a[1], c.a[3]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 4 5\n3 7 8 0\n4 7 8 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArrayNewSimulation,
     ANegativeSizeAssignedToAClassPropertyIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  class C; int a []; endclass\n"
      "  C c = new;\n"
      "  int n = -1;\n"
      "  initial c.a = new[n];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "dynamic array new[] size is negative", 5,
                            "7.5.1"));
}

TEST(DynamicArrayNewSimulation, ADeclarationsNewStartsEachElementAtItsDefault) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  logic [3:0] pl [] = new[2];\n"
          "  int pi [] = new[2];\n"
          "endpackage\n"
          "module t;\n"
          "  typedef logic [1:0] n_t;\n"
          "  logic [3:0] l [] = new[2];\n"
          "  n_t n [] = new[1];\n"
          "  logic [3:0] s [] = '{4'h5};\n"
          "  logic [3:0] g [] = new[2](s);\n"
          "  bit [1:0] b [] = new[1];\n"
          "  initial begin\n"
          "    $display(\"%b %b %b %b\", l[0], l[1], n[0], b[0]);\n"
          "    $display(\"%b %b %b %0d\", g[0], g[1], p::pl[1], p::pi[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "xxxx xxxx xx 00\n"
      "0101 xxxx xxxx 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     HandlesAndRealsOfABlockOrAPackageStartAtNullAnd0) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "package p;\n"
                "  class C; int v = 3; endclass\n"
                "  typedef real r_t;\n"
                "  C pc [] = new[2];\n"
                "  C pq [$];\n"
                "  r_t pr [] = new[1];\n"
                "endpackage\n"
                "module t;\n"
                "  import p::*;\n"
                "  class Q; C cq [$]; endclass\n"
                "  typedef logic [1:0] n_t;\n"
                "  typedef struct { logic [1:0] v; } s_t;\n"
                "  function automatic int nulls();\n"
                "    C b [];\n"
                "    b = new[2];\n"
                "    return (b[0] == null) + (b[1] == null);\n"
                "  endfunction\n"
                "  initial begin\n"
                "    C b []; r_t r []; n_t n []; s_t s []; Q q;\n"
                "    b = new[2]; r = new[1]; n = new[1]; s = new[1]; q = new;\n"
                "    $display(\"%0d %0d %0d\", b[0] == null, pc[1] == null, "
                "nulls());\n"
                "    $display(\"%f %f %b %b\", r[0], pr[0], n[0], s[0].v);\n"
                "    $display(\"%0d %0d\", q.cq[3] == null, pq[3] == null);\n"
                "  end\n"
                "endmodule\n",
                f),
            "1 1 2\n"
            "0.000000 0.000000 xx xx\n"
            "1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     AnElementArrayOrRowsResizedWithThemselvesAreKept) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  int aq [2][];\n"
                "  int aa [int][];\n"
                "  int d [][];\n"
                "  initial begin\n"
                "    aq[0] = '{7, 8}; aq[0] = new[3](aq[0]);\n"
                "    aa[5] = '{4, 6}; aa[5] = new[1](aa[5]);\n"
                "    $display(\"%0d %0d %0d\", aq[0][0], aq[0][1], aq[0][2]);\n"
                "    $display(\"%0d %0d\", aa[5].size(), aa[5][0]);\n"
                "    d = '{'{1, 2}, '{3}};\n"
                "    d[0] = new[3](d[0]);\n"
                "    d = new[3](d);\n"
                "    $display(\"%0d %0d %0d\", d[0].size(), d[1].size(), "
                "d[2].size());\n"
                "    $display(\"%0d %0d %0d\", d[0][1], d[0][2], d[1][0]);\n"
                "    d = new[1](d);\n"
                "    $display(\"%0d %0d\", d.size(), d[0][1]);\n"
                "  end\n"
                "endmodule\n",
                f),
            "7 8 0\n"
            "1 4\n"
            "3 1 0\n"
            "2 0 3\n"
            "1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     ADeclarationsNewCopiesAFixedArrayOrATypedPattern) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int a3_t [3];\n"
          "  int src [3] = '{4, 5, 6};\n"
          "  int p [] = new[2](a3_t'{7, 8, 9});\n"
          "  int c [] = new[4](src);\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d\", p.size(), p[0], p[1]);\n"
          "    $display(\"%0d %0d %0d %0d\", c.size(), c[0], c[2], c[3]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 7 8\n"
      "4 4 6 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation, ADeclarationsNewCopiesTheArrayACallReturns) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  typedef int a3_t [3];\n"
          "  function automatic a3_t g(); return '{4, 5, 6}; endfunction\n"
          "  int pd [] = new[2](g());\n"
          "endpackage\n"
          "module t;\n"
          "  typedef int b3_t [3];\n"
          "  typedef int dyn_t [];\n"
          "  typedef int que_t [$];\n"
          "  function automatic b3_t g(); return '{7, 8, 9}; endfunction\n"
          "  function automatic dyn_t h(); return '{1, 2}; endfunction\n"
          "  function automatic que_t k(); return '{3, 4, 5}; endfunction\n"
          "  int cut [] = new[2](g());\n"
          "  int grown [] = new[3](h());\n"
          "  int lone [] = new[1](k());\n"
          "  function automatic int held();\n"
          "    int ld [] = new[2](g());\n"
          "    return ld.size() * 100 + ld[0] * 10 + ld[1];\n"
          "  endfunction\n"
          "  initial begin\n"
          "    $display(\"%0d %0d\", p::pd.size(), p::pd[1]);\n"
          "    $display(\"%0d %0d %0d\", cut.size(), cut[0], cut[1]);\n"
          "    $display(\"%0d %0d %0d\", grown.size(), grown[1], grown[2]);\n"
          "    $display(\"%0d %0d %0d\", lone.size(), lone[0], held());\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 5\n"
      "2 7 8\n"
      "3 2 0\n"
      "1 3 278\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation, AClassPropertysNewCopiesTheArrayACallReturns) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef int a3_t [3];\n"
          "  typedef string s2_t [2];\n"
          "  typedef real r2_t [2];\n"
          "  function automatic a3_t g(); return '{4, 5, 6}; endfunction\n"
          "  function automatic s2_t w();\n"
          "    return '{\"ab\", \"longer than eight\"};\n"
          "  endfunction\n"
          "  function automatic r2_t v(); return '{1.5, 2.5}; endfunction\n"
          "  class C;\n"
          "    int kd [] = new[2](g());\n"
          "    int kp [] = new[4](a3_t'{7, 8, 9});\n"
          "    string ks [] = new[3](w());\n"
          "    real kr [] = new[2](v());\n"
          "    static int sd [] = new[2](g());\n"
          "  endclass\n"
          "  C c;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    $display(\"%0d %0d\", c.kd.size(), c.kd[1]);\n"
          "    $display(\"%0d %0d %0d\", c.kp.size(), c.kp[2], c.kp[3]);\n"
          "    $display(\"%0d [%s] [%s]\", c.ks.size(), c.ks[1], c.ks[2]);\n"
          "    $display(\"%0d %0.1f\", c.kr.size(), c.kr[1]);\n"
          "    $display(\"%0d %0d\", C::sd.size(), C::sd[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 5\n"
      "4 9 0\n"
      "3 [longer than eight] []\n"
      "2 2.5\n"
      "2 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     ADeclarationsNewCopiesASliceAMemberOrTheArrayAConditionChooses) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { int n; int v [3]; } s_t;\n"
                 "  int src [5] = '{1, 2, 3, 4, 5};\n"
                 "  s_t s = '{9, '{6, 7, 8}};\n"
                 "  int a [2] = '{10, 11}, b [2] = '{12, 13};\n"
                 "  bit on = 1, off = 0;\n"
                 "  int sl [] = new[2](src[1:3]);\n"
                 "  int mb [] = new[4](s.v);\n"
                 "  int yes [] = new[2](on ? a : b);\n"
                 "  int no [] = new[3](off ? a : b);\n"
                 "  initial begin\n"
                 "    $display(\"%0d %0d %0d\", sl.size(), sl[0], sl[1]);\n"
                 "    $display(\"%0d %0d %0d\", mb.size(), mb[2], mb[3]);\n"
                 "    $display(\"%0d %0d %0d\", yes.size(), yes[0], yes[1]);\n"
                 "    $display(\"%0d %0d %0d\", no.size(), no[1], no[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 2 3\n"
      "4 8 0\n"
      "2 10 11\n"
      "3 13 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation, ANamedTwoStateTypesElementsStartAtZero) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef bit [3:0] n2_t;\n"
                       "  n2_t pn [] = new[2];\n"
                       "endpackage\n"
                       "module t;\n"
                       "  typedef bit [3:0] b_t;\n"
                       "  typedef int i_t;\n"
                       "  function automatic int zeros();\n"
                       "    b_t b [];\n"
                       "    b = new[2];\n"
                       "    return (b[0] === 4'b0) + (b[1] === 4'b0);\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    b_t b []; i_t i [];\n"
                       "    b = new[2]; i = new[1];\n"
                       "    $display(\"%b %b %0d\", b[0], p::pn[1], i[0]);\n"
                       "    $display(\"%0d\", zeros());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0000 0000 0\n"
            "2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     AnElementArrayOfEachKindGrowsAndShrinksWithItself) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int aq [2][];\n"
                 "  int aa [int][];\n"
                 "  int d [][];\n"
                 "  initial begin\n"
                 "    aq[1] = '{7, 8, 9}; aq[1] = new[2](aq[1]);\n"
                 "    $display(\"%0d %0d %0d\", aq[1].size(), aq[1][0], "
                 "aq[1][1]);\n"
                 "    aa[5] = '{4, 6}; aa[5] = new[3](aa[5]);\n"
                 "    $display(\"%0d %0d %0d %0d\", aa[5].size(), aa[5][0], "
                 "aa[5][1], aa[5][2]);\n"
                 "    d = '{'{1, 2, 3}, '{4}};\n"
                 "    d[0] = new[1](d[0]);\n"
                 "    $display(\"%0d %0d %0d\", d[0].size(), d[0][0], "
                 "d[1][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 7 8\n"
      "3 4 6 0\n"
      "1 1 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation, RowsResizedWithAnotherArrayAreItsCopies) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int d [][];\n"
                 "  int e [][];\n"
                 "  initial begin\n"
                 "    e = '{'{5, 6}, '{7}};\n"
                 "    d = new[3](e);\n"
                 "    e[0][0] = 9;\n"
                 "    $display(\"%0d %0d %0d %0d\", d.size(), d[0].size(), "
                 "d[1].size(), d[2].size());\n"
                 "    $display(\"%0d %0d %0d\", d[0][0], d[0][1], d[1][0]);\n"
                 "    d = new[1](e);\n"
                 "    $display(\"%0d %0d %0d\", d.size(), d[0].size(), "
                 "d[0][0]);\n"
                 "    $display(\"%0d %0d\", e.size(), e[1][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3 2 1 0\n"
      "5 6 7\n"
      "1 2 9\n"
      "2 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     AnArrayOfHandlesGivenItsSizeConstructsNoObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  static int made;\n"
          "  function new(int n = 0); made++; endfunction\n"
          "endclass\n"
          "class H;\n"
          "  C dd [][];\n"
          "  C fd [2][];\n"
          "  static C sd [][];\n"
          "  function void resize();\n"
          "    dd = new[2]; this.dd[1] = new[3]; sd = new[4];\n"
          "  endfunction\n"
          "  function void widen(); this.dd = new[9]; endfunction\n"
          "endclass\n"
          "module t;\n"
          "  typedef struct { int n; C d []; } s_t;\n"
          "  C dd [][];\n"
          "  C fd [2][];\n"
          "  C ad [string][];\n"
          "  s_t s;\n"
          "  H h = new;\n"
          "  initial begin\n"
          "    dd = new[2]; dd[1] = new[3]; fd[0] = new[4];\n"
          "    ad[\"k\"] = new[5]; s.d = new[6];\n"
          "    $display(\"%0d %0d %0d %0d %0d\", dd.size(), dd[1].size(),\n"
          "             fd[0].size(), ad[\"k\"].size(), s.d.size());\n"
          "    h.resize();\n"
          "    $display(\"%0d %0d %0d\", h.dd.size(), h.dd[1].size(),\n"
          "             H::sd.size());\n"
          "    h.dd = new[5]; h.dd[4] = new[6]; h.fd[1] = new[7];\n"
          "    H::sd = new[8];\n"
          "    $display(\"%0d %0d %0d %0d\", h.dd.size(), h.dd[4].size(),\n"
          "             h.fd[1].size(), H::sd.size());\n"
          "    h.widen();\n"
          "    $display(\"%0d %0d\", h.dd.size(), C::made);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 3 4 5 6\n"
      "2 3 4\n"
      "5 6 7 8\n"
      "9 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     ATypedPatternFillsTheNewOfAPackagesAndAFunctionsArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  typedef int a3_t [3];\n"
          "  int pd [] = new[2](a3_t'{7, 8, 9});\n"
          "endpackage\n"
          "module t;\n"
          "  typedef int b3_t [3];\n"
          "  function automatic int held();\n"
          "    int ld [] = new[4](b3_t'{4, 5, 6});\n"
          "    return ld.size() * 1000 + ld[0] * 100 + ld[2] * 10 + ld[3];\n"
          "  endfunction\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d\", p::pd.size(), p::pd[0], p::pd[1]);\n"
          "    $display(\"%0d\", held());\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 7 8\n"
      "4460\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArrayNewSimulation,
     NewSizesAnArrayInAClassThatDeclaresAConstructor) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int md [];\n"
          "  class C;\n"
          "    int dd [][];\n"
          "    static int sd [][];\n"
          "    function new(int n); dd = new[n]; dd[1] = new[4]; endfunction\n"
          "    function int held(int n);\n"
          "      int ld [];\n"
          "      ld = new[n];\n"
          "      ld[1] = 7;\n"
          "      ld = new[n + 1](ld);\n"
          "      md = new[n + 2];\n"
          "      sd = new[n + 3];\n"
          "      return ld.size() * 10 + ld[1];\n"
          "    endfunction\n"
          "  endclass\n"
          "  class D extends C;\n"
          "    int ed [][];\n"
          "    function new(); super.new(3); ed = new[5]; endfunction\n"
          "  endclass\n"
          "  C c;\n"
          "  D d;\n"
          "  initial begin\n"
          "    c = new(2);\n"
          "    d = new;\n"
          "    $display(\"%0d %0d %0d %0d\", c.dd.size(), c.dd[1].size(),\n"
          "             d.dd.size(), d.ed.size());\n"
          "    $display(\"%0d\", c.held(2));\n"
          "    $display(\"%0d %0d\", md.size(), C::sd.size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 4 3 5\n"
      "37\n"
      "4 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
