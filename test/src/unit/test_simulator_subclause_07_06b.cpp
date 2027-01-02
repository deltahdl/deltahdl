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

struct StringArrayWrite {
  std::string how;
  std::string declared;
  std::string assigned;
  std::string first = "sa[0]";
  std::string second = "sa[1]";
};

void ExpectBothStringsWhole(const StringArrayWrite& write) {
  SCOPED_TRACE(write.how);
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  string sa [2], from [2] = '{\"a\", \"longer than eight\"};\n"
                "  string m [2][2], wide [4];\n" +
                    write.declared + "  initial begin\n" + write.assigned +
                    "    #1 $display(\"%0d %0d %s\", " + write.first +
                    ".len(), " + write.first + "[0], " + write.second +
                    ");\n"
                    "  end\n"
                    "endmodule\n",
                f),
            "1 97 longer than eight\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AConcatenationKeepsEachStringWhole) {
  const std::string kOne = "  string one [1] = '{\"longer than eight\"};\n";
  ExpectBothStringsWhole({.how = "blocking",
                          .declared = "",
                          .assigned = "    sa = {\"a\", from[1]};\n"});
  ExpectBothStringsWhole({.how = "nonblocking",
                          .declared = "",
                          .assigned = "    sa <= {\"a\", from[1]};\n"});
  ExpectBothStringsWhole({.how = "blocking, with an array as an item",
                          .declared = kOne,
                          .assigned = "    sa = {\"a\", one};\n"});
  ExpectBothStringsWhole({.how = "nonblocking, with an array as an item",
                          .declared = kOne,
                          .assigned = "    sa <= {\"a\", one};\n"});
  ExpectBothStringsWhole({.how = "to a row",
                          .declared = "",
                          .assigned = "    m[1] = {\"a\", from[1]};\n",
                          .first = "m[1][0]",
                          .second = "m[1][1]"});
  ExpectBothStringsWhole({.how = "by a continuous assignment",
                          .declared = "  string w [2];\n"
                                      "  assign w = {from[0], from[1]};\n",
                          .assigned = "",
                          .first = "w[0]",
                          .second = "w[1]"});
}

TEST(ArrayAssignmentSimulation, APatternKeepsEachStringWhole) {
  ExpectBothStringsWhole(
      {.how = "by position",
       .declared = "",
       .assigned = "    sa = '{\"a\", \"longer than eight\"};\n"});
  ExpectBothStringsWhole(
      {.how = "by index",
       .declared = "",
       .assigned = "    sa = '{1: \"longer than eight\", 0: \"a\"};\n"});
  ExpectBothStringsWhole(
      {.how = "by default",
       .declared = "",
       .assigned = "    sa = '{0: \"a\", default: \"longer than eight\"};\n"});
  ExpectBothStringsWhole(
      {.how = "by replication",
       .declared = "",
       .assigned = "    m = '{2{'{\"a\", \"longer than eight\"}}};\n",
       .first = "m[1][0]",
       .second = "m[1][1]"});
  ExpectBothStringsWhole({.how = "to an array of a block",
                          .declared = "",
                          .assigned =
                              "    begin\n"
                              "      string own [2];\n"
                              "      own = '{\"a\", \"longer than eight\"};\n"
                              "      sa = own;\n"
                              "    end\n"});
}

TEST(ArrayAssignmentSimulation, ADeclarationKeepsEachStringWhole) {
  ExpectBothStringsWhole({.how = "of one dimension",
                          .declared = "",
                          .assigned = "",
                          .first = "from[0]",
                          .second = "from[1]"});
  ExpectBothStringsWhole(
      {.how = "of two dimensions",
       .declared = "  string d [2][2] = '{'{\"p\", \"q\"},\n"
                   "                      '{\"a\", \"longer than eight\"}};\n",
       .assigned = "",
       .first = "d[1][0]",
       .second = "d[1][1]"});
}

TEST(ArrayAssignmentSimulation, ACopyOverShorterStringsKeepsEachWhole) {
  const std::string kShort =
      "    sa = '{\"p\", \"q\"}; wide = '{\"r\", \"s\", \"t\", \"u\"};\n"
      "    m = '{'{\"v\", \"w\"}, '{\"x\", \"y\"}};\n";
  ExpectBothStringsWhole({.how = "an array",
                          .declared = "",
                          .assigned = kShort + "    sa = from;\n"});
  ExpectBothStringsWhole(
      {.how = "a queue",
       .declared = "  string q [$];\n",
       .assigned = kShort + "    q.push_back(\"a\");\n"
                            "    q.push_back(\"longer than eight\");\n"
                            "    sa = q;\n"});
  ExpectBothStringsWhole({.how = "into a slice",
                          .declared = "",
                          .assigned = kShort + "    wide[1:2] = from;\n",
                          .first = "wide[1]",
                          .second = "wide[2]"});
  ExpectBothStringsWhole({.how = "out of a slice",
                          .declared = "",
                          .assigned = kShort + "    wide[1:2] = from;\n"
                                               "    sa = wide[1:2];\n"});
  ExpectBothStringsWhole({.how = "into a row",
                          .declared = "",
                          .assigned = kShort + "    m[1] = from;\n",
                          .first = "m[1][0]",
                          .second = "m[1][1]"});
  ExpectBothStringsWhole(
      {.how = "out of a structure",
       .declared = "  typedef struct { string v [2]; } s_t;\n"
                   "  s_t s;\n",
       .assigned = kShort + "    s.v[0] = \"a\";\n"
                            "    s.v[1] = \"longer than eight\";\n"
                            "    sa = s.v;\n"});
  ExpectBothStringsWhole({.how = "out of a function",
                          .declared =
                              "  typedef string pair_t [2];\n"
                              "  function automatic pair_t f();\n"
                              "    return '{\"a\", \"longer than eight\"};\n"
                              "  endfunction\n",
                          .assigned = kShort + "    sa = f();\n"});
}

TEST(ArrayAssignmentSimulation, APropertyOfTwoDimensionsKeepsEachStringWhole) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; string m [2][2]; endclass\n"
                       "module t;\n"
                       "  C h;\n"
                       "  initial begin\n"
                       "    h = new;\n"
                       "    h.m = '{'{\"p\", \"q\"}, '{\"a\", \"longer than "
                       "eight\"}};\n"
                       "    $display(\"%s %s %s\", h.m[0][1], h.m[1][0], "
                       "h.m[1][1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "q a longer than eight\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AnUnknownConditionComparesWholeStrings) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  string sa [3], a [3] = '{\"one long string\", \"same\",\n"
                 "                           \"the same long string\"};\n"
                 "  string b [3] = '{\"two long string\", \"same\",\n"
                 "                   \"the same long string\"};\n"
                 "  logic x = 1'bx;\n"
                 "  initial begin\n"
                 "    sa = x ? a : b;\n"
                 "    $display(\"%0d [%s] [%s]\", sa[0].len(), sa[1], "
                 "sa[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 [same] [the same long string]\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, EachElementConvertsBetweenRealAndInteger) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  real r = 1.6, ra [2], rd [2] = '{3, 5};\n"
                "  int n = 3, ia [2], id [2] = '{1.6, -2.5};\n"
                "  real rm [2][2] = '{'{1, 3}, '{5, 7}};\n"
                "  int im [2][2] = '{'{0.5, 1.4}, '{2.6, 3.5}};\n"
                "  initial begin\n"
                "    $display(\"%0d %0d %.2f %.2f\", id[0], id[1], rd[0] / 2,\n"
                "             rd[1] / 2);\n"
                "    $display(\"%0d %0d %.2f %.2f\", im[0][0], im[1][1],\n"
                "             rm[0][1] / 2, rm[1][0] / 2);\n"
                "    ia = {r, -2.5}; ra = {n, 5};\n"
                "    $display(\"%0d %0d %.2f %.2f\", ia[0], ia[1], ra[0] / 2,\n"
                "             ra[1] / 2);\n"
                "    ia <= {3.5, r}; ra <= {7, n};\n"
                "    #1 $display(\"%0d %0d %.2f %.2f\", ia[0], ia[1],\n"
                "                ra[0] / 2, ra[1] / 2);\n"
                "    ia = '{r, 4.5}; ra = '{n, 9};\n"
                "    $display(\"%0d %0d %.2f %.2f\", ia[0], ia[1], ra[0] / 2,\n"
                "             ra[1] / 2);\n"
                "    im = '{'{r, 0.4}, '{default: 5.5}};\n"
                "    rm = '{'{n, 1}, '{default: 11}};\n"
                "    $display(\"%0d %0d %.2f %.2f\", im[0][0], im[1][1],\n"
                "             rm[0][0] / 2, rm[1][0] / 2);\n"
                "  end\n"
                "endmodule\n",
                f),
            "2 -3 1.50 2.50\n"
            "1 4 1.50 2.50\n"
            "2 -3 1.50 2.50\n"
            "4 2 3.50 1.50\n"
            "2 5 1.50 4.50\n"
            "2 6 1.50 5.50\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AnUnknownBitBecomesZeroInATwoStateElement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic l = 1'bx;\n"
                 "  bit b [2], d [2] = '{1'bx, 1'b1};\n"
                 "  bit [1:0] m [2][2], dm [1][2] = '{'{2'bx1, 2'b1z}};\n"
                 "  initial begin\n"
                 "    $display(\"%b%b %b %b\", d[0], d[1], dm[0][0], "
                 "dm[0][1]);\n"
                 "    b = '{1'b1, 1'b1}; b = {l, 1'b1};\n"
                 "    $display(\"%b%b\", b[0], b[1]);\n"
                 "    b = '{1'b1, 1'b1}; b = '{1'b1, l};\n"
                 "    $display(\"%b%b\", b[0], b[1]);\n"
                 "    m = '{'{2'b11, {l, 1'b1}}, '{default: {1'b1, l}}};\n"
                 "    $display(\"%b %b %b\", m[0][0], m[0][1], m[1][1]);\n"
                 "    b = '{1'b1, 1'b1}; b <= {l, 1'b1};\n"
                 "    #1 $display(\"%b%b\", b[0], b[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "01 01 10\n"
      "01\n"
      "10\n"
      "11 01 10\n"
      "01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AStructuresArrayOfRealsFillsAnArrayOfReals) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { real v [2]; } s_t;\n"
                       "  function automatic s_t f();\n"
                       "    s_t s;\n"
                       "    s.v[0] = 1.5; s.v[1] = -2.25;\n"
                       "    return s;\n"
                       "  endfunction\n"
                       "  s_t s;\n"
                       "  real ra [2];\n"
                       "  initial begin\n"
                       "    s = f(); ra = s.v;\n"
                       "    $display(\"%.2f %.2f\", ra[0], ra[1]);\n"
                       "    ra = '{0.0, 0.0}; ra = f().v;\n"
                       "    $display(\"%.2f %.2f\", ra[0], ra[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1.50 -2.25\n"
            "1.50 -2.25\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NetArrayAssignment, DISABLED_ReachesAnArrayOrASliceNamedByAPath) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module low;
  wire w [1:0];
  wire x [1:0];
  wire [1:0] y [3:0];
endmodule
module t;
  low m();
  wire v [1:0];
  assign v[1] = 1, v[0] = 0;
  assign m.w = '{1'b1, 1'b0};
  assign m.x = v;
  assign m.y[2:1] = '{2'b10, 2'b01};
  initial begin
    #1 $write("%b%b %b%b ", m.w[1], m.w[0], m.x[1], m.x[0]);
    $display("%b %b", m.y[2], m.y[1]);
  end
endmodule
)",
                       f),
            "10 10 10 01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
