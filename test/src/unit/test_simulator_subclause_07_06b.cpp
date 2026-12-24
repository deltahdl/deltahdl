#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ArrayAssignmentThroughTopName, AnArrayOrRowNamedFromTheTopIsCopied) {
  SimFixture f;
  std::string out = RunCapture(
      "module u;\n"
      "  int z [2], v [2], e [2];\n"
      "  initial begin\n"
      "    #2;\n"
      "    z = t.g; v = $root.t.g; e = t.m[0];\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", z[0], z[1], v[0], v[1], "
      "e[0], e[1], t.s);\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  int g [2] = '{2, 3};\n"
      "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
      "  int s = 5;\n"
      "  for (genvar i = 0; i < 2; i++) begin : gb\n"
      "    int ga [2];\n"
      "    initial ga = '{i + 1, i + 2};\n"
      "  end\n"
      "  u u1();\n"
      "  int x [2], y [2], w [2], r [2], k [2];\n"
      "  initial begin\n"
      "    #1;\n"
      "    x = gb[1].ga; y = t.g; w = $root.t.m[1]; r = t.m[1]; k = m[1];\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", x[0], "
      "x[1], y[0], y[1], w[0], w[1], r[0], r[1], k[0], k[1], t.s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 3 2 3 3 4 3 4 3 4 5\n2 3 2 3 1 2 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentThroughTopName, AnArrayOrRowNamedFromTheTopIsWritten) {
  SimFixture f;
  std::string out = RunCapture(
      "module u;\n"
      "  int k [2] = '{8, 9};\n"
      "  initial begin\n"
      "    #1;\n"
      "    $root.t.m[1] = k;\n"
      "    t.m[0] = k;\n"
      "    $root.t.a = '{'{1}, '{2, 3}};\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  int g [2];\n"
      "  int m [2][2];\n"
      "  int a [2][$];\n"
      "  int x [2] = '{6, 7};\n"
      "  u u1();\n"
      "  initial begin\n"
      "    #1;\n"
      "    t.g = x;\n"
      "    #1;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", g[0], g[1], m[1][0], "
      "m[1][1], m[0][0], m[0][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", a[0].size(), a[1].size(), a[0][0], "
      "a[1][1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "6 7 8 9 8 9\n1 2 1 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSimulation, ACopyPairsEachDimensionFromItsLeftBound) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  byte b[0:1][2], a[1:0][2], c[2][1:0], d[1:0][1:0], e[2][2];\n"
          "  initial begin\n"
          "    b = '{'{8'h11, 8'h22}, '{8'h33, 8'h44}};\n"
          "    a = b; c = b; d = b; e = d;\n"
          "    $display(\"%h%h%h%h\", a[1][0], a[1][1], a[0][0], a[0][1]);\n"
          "    $display(\"%h%h%h%h\", c[0][1], c[0][0], c[1][1], c[1][0]);\n"
          "    $display(\"%h%h%h%h\", d[1][1], d[1][0], d[0][1], d[0][0]);\n"
          "    $display(\"%h%h%h%h\", e[0][0], e[0][1], e[1][0], e[1][1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "11223344\n11223344\n11223344\n11223344\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSimulation, AnotherArrayInitializesADynamicClassProperty) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int src [2] = '{8, 9};\n"
                       "  class C;\n"
                       "    int b [2] = '{3, 4};\n"
                       "    int q [$] = {5, 6, 7};\n"
                       "    int from_fixed [] = b;\n"
                       "    int from_queue [] = q;\n"
                       "    int from_dynamic [] = from_queue;\n"
                       "    int from_module [] = src;\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    $display(\"%0d %0d %0d\", c.from_fixed.size(), "
                       "c.from_fixed[0],\n"
                       "             c.from_fixed[1]);\n"
                       "    $display(\"%0d %0d %0d\", c.from_queue.size(), "
                       "c.from_queue[0],\n"
                       "             c.from_queue[2]);\n"
                       "    $display(\"%0d %0d %0d\", c.from_dynamic.size(), "
                       "c.from_dynamic[1],\n"
                       "             c.from_dynamic[2]);\n"
                       "    $display(\"%0d %0d %0d\", c.from_module.size(), "
                       "c.from_module[0],\n"
                       "             c.from_module[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 3 4\n3 5 7\n3 6 7\n2 8 9\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSimulation,
     AnotherArrayInitializesAFixedSizeClassProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C;\n"
          "    int b [2] = '{3, 4};\n"
          "    int q [$] = {5, 6, 7};\n"
          "    int d [] = b;\n"
          "    int down [1:0] = b;\n"
          "    int three [3] = q;\n"
          "    int two [2] = d;\n"
          "    int grid [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "    int copy [1:0][2] = grid;\n"
          "  endclass\n"
          "  C c = new;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d\", c.down[1], c.down[0]);\n"
          "    $display(\"%0d %0d %0d\", c.three[0], c.three[1], c.three[2]);\n"
          "    $display(\"%0d %0d\", c.two[0], c.two[1]);\n"
          "    $display(\"%0d %0d %0d %0d\", c.copy[1][0], c.copy[1][1], "
          "c.copy[0][0],\n"
          "             c.copy[0][1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "3 4\n5 6 7\n3 4\n1 2 3 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSimulation, AnotherStaticPropertyInitializesAStaticOne) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C;\n"
          "    static int b [2] = '{3, 4};\n"
          "    static int d [] = b;\n"
          "    static int down [1:0] = d;\n"
          "    static int grid [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "    static int copy [2][2] = grid;\n"
          "  endclass\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d\", C::d.size(), C::d[0], C::d[1]);\n"
          "    $display(\"%0d %0d\", C::down[1], C::down[0]);\n"
          "    $display(\"%0d %0d\", C::copy[0][1], C::copy[1][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 3 4\n3 4\n2 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSimulation, AnArrayACallReturnsInitializesAClassProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int a_t [2];\n"
                 "  int src [3] = '{4, 5, 6};\n"
                 "  function automatic a_t f(); return '{8, 9}; endfunction\n"
                 "  class C;\n"
                 "    int d [] = f();\n"
                 "    int e [2] = f();\n"
                 "    int g [] = src.find(x) with (x > 4);\n"
                 "  endclass\n"
                 "  C c;\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    $display(\"%0d %0d %0d\", c.d.size(), c.d[0], c.d[1]);\n"
                 "    $display(\"%0d %0d\", c.e[0], c.e[1]);\n"
                 "    $display(\"%0d %0d %0d\", c.g.size(), c.g[0], c.g[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 8 9\n8 9\n2 5 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSimulation, AQueueOfAnotherSizeLeavesAFixedClassProperty) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int q [$] = {5, 6, 7};\n"
                       "    int two [2] = q;\n"
                       "  endclass\n"
                       "  C c = new;\n"
                       "  initial $display(\"%0d %0d\", c.two[0], c.two[1]);\n"
                       "endmodule\n",
                       f),
            "0 0\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 4, "7.6"));
}

TEST(ArrayAssignmentSimulation, AFixedArrayOfQueuesAssignedToItselfKeepsEach) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int x [2][$];\n"
                 "  initial begin\n"
                 "    x[0].push_back(2);\n"
                 "    x[1].push_back(3);\n"
                 "    x[1].push_back(4);\n"
                 "    x = x;\n"
                 "    $display(\"%0d %0d %0d %0d\", x[0].size(), x[0][0],\n"
                 "             x[1].size(), x[1][1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 2 2 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSimulation, AScopedArrayOfQueuesCopiesIntoAQueueOfQueues) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  int fa [2][$];\n"
                 "endpackage\n"
                 "module u;\n"
                 "  int ua [2][$];\n"
                 "  initial ua[1].push_back(4);\n"
                 "endmodule\n"
                 "module t;\n"
                 "  int qq [$][$], qi [$][$];\n"
                 "  u u1();\n"
                 "  initial begin\n"
                 "    p::fa[0].push_back(5);\n"
                 "    p::fa[1].push_back(6);\n"
                 "    p::fa[1].push_back(7);\n"
                 "    #1;\n"
                 "    qq.push_back('{9});\n"
                 "    qq = p::fa;\n"
                 "    qi = u1.ua;\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", qq.size(),\n"
                 "             qq[0][0], qq[1].size(), qq[1][1], qi.size(),\n"
                 "             qi[0].size(), qi[1][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 5 2 7 2 0 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayAssignmentSimulation, AStructuresArrayOfStringsIsCopiedIntoAQueue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { string v [2]; } s_t;\n"
                 "  string q [$];\n"
                 "  class C;\n"
                 "    s_t s;\n"
                 "    function void take(); q = s.v; endfunction\n"
                 "  endclass\n"
                 "  s_t m, a [2];\n"
                 "  C c;\n"
                 "  initial begin\n"
                 "    m.v[0] = \"b\"; m.v[1] = \"abcdefghij\";\n"
                 "    q = m.v;\n"
                 "    $display(\"%0d [%s] [%s]\", q.size(), q[0], q[1]);\n"
                 "    a[1].v[0] = \"klmnopqrst\"; a[1].v[1] = \"x\";\n"
                 "    q = a[1].v;\n"
                 "    $display(\"%0d [%s] [%s]\", q.size(), q[0], q[1]);\n"
                 "    c = new;\n"
                 "    c.s.v[0] = \"m\"; c.s.v[1] = \"nopqrstuvw\";\n"
                 "    q = c.s.v;\n"
                 "    $display(\"%0d [%s] [%s]\", q.size(), q[0], q[1]);\n"
                 "    c.s.v[0] = \"yz\";\n"
                 "    c.take();\n"
                 "    $display(\"%0d [%s] [%s]\", q.size(), q[0], q[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 [b] [abcdefghij]\n"
      "2 [klmnopqrst] [x]\n"
      "2 [m] [nopqrstuvw]\n"
      "2 [yz] [nopqrstuvw]\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
