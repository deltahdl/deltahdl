#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(ArrayArgPassing, AFormalWithANegativeBoundTakesAConcatenation) {
  auto v = RunAndGet(
      "module t;\n"
      "  int result;\n"
      "  function automatic int f(int a[-1:1]);\n"
      "    return a[-1] * 100 + a[0] * 10 + a[1];\n"
      "  endfunction\n"
      "  initial result = f({1, 2, 3});\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 123u);
}

TEST(ArrayArgPassing, AFormalWithANegativeBoundTakesAQueue) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {4, 5, 6};\n"
      "  int result;\n"
      "  function automatic int f(int a[1:-1]);\n"
      "    return a[1] * 100 + a[0] * 10 + a[-1];\n"
      "  endfunction\n"
      "  initial result = f(q);\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 456u);
}

TEST(ArrayArgPassing, AFormalWithANegativeBoundPairsAnArrayLeftToRight) {
  auto v = RunAndGet(
      "module t;\n"
      "  int m[0:2] = '{1, 2, 3};\n"
      "  int result;\n"
      "  function automatic int f(int a[-1:1]);\n"
      "    return a[-1] * 100 + a[0] * 10 + a[1];\n"
      "  endfunction\n"
      "  initial result = f(m);\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 123u);
}

TEST(ArrayArgPassing, AnOutputFormalWithANegativeBoundCopiesOutLeftToRight) {
  auto v = RunAndGet(
      "module t;\n"
      "  int m[0:2];\n"
      "  int result;\n"
      "  task automatic w(output int a[-1:1]);\n"
      "    a[-1] = 7; a[0] = 8; a[1] = 9;\n"
      "  endtask\n"
      "  initial begin\n"
      "    w(m);\n"
      "    result = m[0] * 100 + m[1] * 10 + m[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 789u);
}

TEST(ArrayArgPassing, AnInnerFormalDimensionWithANegativeBoundPairsByPosition) {
  auto v = RunAndGet(
      "module t;\n"
      "  int m[2][3];\n"
      "  int result;\n"
      "  function automatic int f(int a[2][-1:1]);\n"
      "    return a[1][-1] * 10 + a[0][1];\n"
      "  endfunction\n"
      "  initial begin\n"
      "    m[1][0] = 4; m[0][2] = 5;\n"
      "    result = f(m);\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 45u);
}

TEST(ArrayArgPassing, AStructureMemberArrayIsCopiedInAndOut) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int a [3]; int m [2][3]; } s_t;\n"
                       "  class K; int p [3]; endclass\n"
                       "  s_t st;\n"
                       "  K k;\n"
                       "  function automatic int sum(input int x [3]);\n"
                       "    return x[0] * 100 + x[1] * 10 + x[2];\n"
                       "  endfunction\n"
                       "  function automatic int sum2(input int x [2][3]);\n"
                       "    return x[0][0] * 10 + x[1][2];\n"
                       "  endfunction\n"
                       "  function automatic int sumd(input int x []);\n"
                       "    return x.size() * 100 + x[0] * 10 + x[2];\n"
                       "  endfunction\n"
                       "  task automatic fill(output int x [3]);\n"
                       "    x = '{5, 6, 7};\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    st.a = '{3, 2, 1};\n"
                       "    st.m = '{'{1, 2, 3}, '{4, 5, 6}};\n"
                       "    $display(\"%0d %0d %0d\", sum(st.a), sum2(st.m), "
                       "sumd(st.m[1]));\n"
                       "    fill(st.a); fill(st.m[0]);\n"
                       "    k = new; fill(k.p);\n"
                       "    $display(\"%0d %0d %0d %0d\", st.a[0], st.a[2], "
                       "st.m[0][1], k.p[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "321 16 346\n5 7 6 7\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayArgPassing, AnArrayNamedThroughAnotherScopeReachesTheFormal) {
  const std::string kSum =
      "  function automatic int sum(int v [2]);\n"
      "    return v[0] * 10 + v[1];\n"
      "  endfunction\n"
      "  function automatic int sum2(int v [2][2]);\n"
      "    return v[0][0] * 1000 + v[0][1] * 100 + v[1][0] * 10 + v[1][1];\n"
      "  endfunction\n";
  struct Place {
    std::string src;
    std::string out;
  };
  const Place kPlaces[] = {
      {.src = "package p;\n"
              "  int a [2] = '{3, 4};\n"
              "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
              "endpackage\n"
              "int ua [2] = '{5, 6};\n"
              "int um [2][2] = '{'{5, 6}, '{7, 8}};\n"
              "module t;\n"
              "  import p::*;\n" +
              kSum +
              "  initial $display(\"%0d %0d %0d %0d %0d %0d\", sum(a), "
              "sum(p::a), sum(ua), sum2(m), sum2(p::m), sum2(um));\n"
              "endmodule\n",
       .out = "34 34 56 1234 1234 5678\n"},
      {.src = "interface ifc;\n"
              "  int ia [2] = '{6, 1};\n"
              "  int im [2][2] = '{'{7, 8}, '{9, 1}};\n"
              "endinterface\n"
              "module t;\n"
              "  ifc i();\n" +
              kSum +
              "  initial #1 $display(\"%0d %0d\", sum(i.ia), sum2(i.im));\n"
              "endmodule\n",
       .out = "61 7891\n"},
      {.src = "module t;\n" + kSum +
              "  for (genvar i = 0; i < 2; i++) begin : g\n"
              "    int ga [2];\n"
              "    int gm [2][2];\n"
              "    initial ga = '{i + 1, i + 2};\n"
              "    initial gm = '{'{i + 4, i}, '{i, i + 5}};\n"
              "  end\n"
              "  initial #1 $display(\"%0d %0d %0d %0d\", sum(g[0].ga), "
              "sum(g[1].ga), g[1].ga[0] * 10 + g[1].ga[1], sum2(g[1].gm));\n"
              "endmodule\n",
       .out = "12 23 23 5116\n"},
  };
  for (const Place& place : kPlaces) {
    SimFixture f;
    EXPECT_EQ(RunCapture(place.src, f), place.out) << place.src;
    EXPECT_FALSE(f.has_errors) << place.src;
  }
}

TEST(ArrayArgPassing, AnArrayOrRowNamedFromTheTopReachesTheFormal) {
  const std::string kSum =
      "  function automatic int sum(int v [2]);\n"
      "    return v[0] * 10 + v[1];\n"
      "  endfunction\n";
  SimFixture f;
  std::string out = RunCapture(
      "module u;\n" + kSum +
          "  initial #2 $display(\"%0d %0d\", sum(t.g), sum(t.m[0]));\n"
          "endmodule\n"
          "module t;\n"
          "  int g [2] = '{2, 3};\n"
          "  int a [2] = '{1, 2};\n"
          "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
          "  u u1();\n" +
          kSum +
          "  initial #1 $display(\"%0d %0d %0d %0d\", sum(m[1]), "
          "sum(t.m[1]), sum($root.t.m[1]), sum($root.t.a));\n"
          "endmodule\n",
      f);
  EXPECT_EQ(out, "34 34 34 12\n23 12\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayArgPassing, AnOutputArrayOfStringsHandsBackEachWholeString) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string got [2];\n"
                       "  string turned [1:0];\n"
                       "  function automatic void fill(output string s [2]);\n"
                       "    s[0] = \"longer than eight characters\";\n"
                       "    s[1] = \"b\";\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    fill(got);\n"
                       "    fill(turned);\n"
                       "    $display(\"%s|%s\", got[0], got[1]);\n"
                       "    $display(\"%s|%s\", turned[1], turned[0]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "longer than eight characters|b\n"
            "longer than eight characters|b\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
