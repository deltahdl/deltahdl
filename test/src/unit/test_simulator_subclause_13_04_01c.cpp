#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_net_body_places.h"

using namespace delta;

namespace {

std::string RowFunctions() {
  return "  typedef int T2 [2][3];\n"
         "  typedef int TI [2];\n"
         "  function automatic T2 fr();\n"
         "    T2 r;\n"
         "    r = '{'{0, 1, 2}, '{10, 11, 12}};\n"
         "    return r;\n"
         "  endfunction\n"
         "  function automatic T2 fn();\n"
         "    fn[1][2] = 5;\n"
         "    fn[0][1] = 7;\n"
         "  endfunction\n"
         "  function automatic T2 fp();\n"
         "    return '{'{1, 2, 3}, '{4, 5, 6}};\n"
         "  endfunction\n"
         "  function automatic TI fa();\n"
         "    return '{5, 6};\n"
         "  endfunction\n";
}

TEST(MultidimensionalReturnSim, AFunctionHandsBackEveryElementOfItsArray) {
  ExpectPrintedInEveryNetBodyPlace(
      "",
      RowFunctions() +
          "  T2 x, n;\n"
          "  int y [2][3];\n"
          "  int r [3];\n"
          "  int s;\n"
          "  initial begin\n"
          "    x = fr();\n"
          "    y = fp();\n"
          "    n = fn();\n"
          "    r = fp()[1];\n"
          "    s = fa()[1];\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", x[0][1],\n"
          "        x[1][2], y[0][0], y[1][1], n[0][1], n[1][2], n[0][0], "
          "r[0],\n"
          "        r[2], s);\n"
          "  end\n",
      "1 12 1 5 7 5 0 4 6 6\n");
}

TEST(MultidimensionalReturnSim,
     EachIndexKeepsItsPlaceAndOneOutOfRangeReadsZero) {
  ExpectPrintedInEveryNetBodyPlace(
      "",
      "  typedef int T2 [2][3];\n"
      "  typedef int TD [1:0][0:2];\n"
      "  function automatic T2 fp();\n"
      "    return '{'{1, 2, 3}, '{4, 5, 6}};\n"
      "  endfunction\n"
      "  function automatic TD fd();\n"
      "    return '{'{1, 2, 3}, '{4, 5, 6}};\n"
      "  endfunction\n"
      "  logic [1:0] xi = 2'bx1;\n"
      "  logic [1:0] zi = 2'bz0;\n"
      "  TD z;\n"
      "  int w [0:1][2:0];\n"
      "  int q [3], p [3];\n"
      "  int o [3] = '{9, 9, 9}, xr [3] = '{9, 9, 9}, dr [3] = '{9, 9, 9};\n"
      "  int br [3] = '{9, 9, 9}, zr [3] = '{9, 9, 9};\n"
      "  initial begin\n"
      "    z = fd();\n"
      "    w = fd();\n"
      "    q = fd()[1];\n"
      "    p = fd()[0];\n"
      "    o = fp()[2];\n"
      "    xr = fp()[xi];\n"
      "    dr = fd()[5];\n"
      "    br = fd()[-1];\n"
      "    zr = fp()[zi];\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", z[1][0], z[0][2], "
      "w[0][2],\n"
      "        w[1][0], p[1], q[0], q[2]);\n"
      "    $display(\"%0d %0d %0d %0d %0d\", o[1], xr[0], dr[2], br[0], "
      "zr[1]);\n"
      "  end\n",
      "1 6 1 6 5 1 3\n0 0 0 0 0\n");
}

TEST(MultidimensionalReturnSim, AnIndexedLocatorResultIsReadAsAnElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int v [$] = '{4, 1, 9};\n"
                       "  int w;\n"
                       "  initial begin\n"
                       "    w = v.find(e) with (e > 3) [1];\n"
                       "    $display(\"%0d\", w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "9\n");
}

TEST(ImplicitVariableSim, AnElementOfAQueueOrAssociativePropertyOfACall) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  int v = 3;\n"
                       "  int q [$] = '{4, 5};\n"
                       "  int a [string] = '{\"s\": 6};\n"
                       "  static int sq [$] = '{7, 8};\n"
                       "  static int sa [string] = '{\"t\": 9};\n"
                       "endclass\n"
                       "class H; C c = new; endclass\n"
                       "module t;\n"
                       "  C live;\n"
                       "  int calls;\n"
                       "  function C mk(); calls++; return live; endfunction\n"
                       "  function automatic H mh(); H h = new; calls++; "
                       "return h; endfunction\n"
                       "  initial begin\n"
                       "    live = new;\n"
                       "    $display(\"%0d %0d %0d %0d\", mk().q[1], "
                       "mk().a[\"s\"], mk().sq[0], mk().sa[\"t\"]);\n"
                       "    $display(\"%0d %0d %0d\", mh().c.v, mh().c.q[0], "
                       "mh().c.a[\"s\"]);\n"
                       "    $display(\"%0d\", calls);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 6 7 9\n3 4 6\n7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitVariableSim, AnAssignmentFromAMethodOfACallRunsTheCallOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class K;\n"
                       "  rand bit [3:0] x;\n"
                       "  constraint lo { x > 2; }\n"
                       "  int q [$] = '{1, 2, 3};\n"
                       "  function int m(); return 9; endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  int calls = 0, r, nb;\n"
                       "  K k = new;\n"
                       "  function K pk(); calls++; return k; endfunction\n"
                       "  function int fb();\n"
                       "    int v;\n"
                       "    v = pk().m();\n"
                       "    return v + pk().q.size();\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    r = pk().m(); $display(\"%0d %0d\", calls, r);\n"
                       "    nb <= pk().m(); #1 $display(\"%0d %0d\", calls, "
                       "nb);\n"
                       "    r = fb(); $display(\"%0d %0d\", calls, r);\n"
                       "    r = pk().q.pop_front(); $display(\"%0d %0d %0d\", "
                       "calls, r, k.q.size());\n"
                       "    r = pk().lo.constraint_mode(); $display(\"%0d "
                       "%0d\", calls, r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 9\n2 9\n4 12\n5 1 2\n6 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitVariableSim, AMemberOfACallsStructureIsAnItemOfAConcatenation) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int x; int y; } s_t;\n"
                       "  function s_t mk(); mk.x = 7; mk.y = 8; endfunction\n"
                       "  int q [$];\n"
                       "  initial begin\n"
                       "    q = {mk().x, 3};\n"
                       "    $display(\"%0d %0d %0d\", q.size(), q[0], q[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 7 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ImplicitVariableSim, AnElementOfAMethodsArrayAndOfAPoppedArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  typedef int m_t [string];\n"
                       "  function m_t tab(); tab[\"x\"] = 5; endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  typedef int d_t [3:1];\n"
                       "  d_t dq [$];\n"
                       "  C c = new;\n"
                       "  function C mk(); return c; endfunction\n"
                       "  int a, b;\n"
                       "  initial begin\n"
                       "    dq.push_back('{1, 2, 3});\n"
                       "    a = mk().tab()[\"x\"];\n"
                       "    b = dq.pop_front()[3];\n"
                       "    $display(\"%0d %0d %0d\", a, b, dq.size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 1 0\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
