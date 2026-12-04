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
          "  T2 x;\n"
          "  int y [2][3];\n"
          "  int r [3];\n"
          "  int s;\n"
          "  initial begin\n"
          "    x = fr();\n"
          "    y = fp();\n"
          "    r = fp()[1];\n"
          "    s = fa()[1];\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\",\n"
          "        x[0][1], x[1][2], y[0][0], y[1][1], fp()[1][2], "
          "fn()[0][1],\n"
          "        fn()[1][2], fn()[0][0], r[0], r[2], s, fa()[1][1]);\n"
          "  end\n",
      "1 12 1 5 6 7 5 0 4 6 6 1\n");
}

TEST(MultidimensionalReturnSim,
     EachIndexKeepsItsPlaceAndOneOutOfRangeReadsZero) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int T2 [2][3];\n"
                       "  typedef int TD [1:0][0:2];\n"
                       "  function automatic T2 fp();\n"
                       "    return '{'{1, 2, 3}, '{4, 5, 6}};\n"
                       "  endfunction\n"
                       "  function automatic TD fd();\n"
                       "    return '{'{1, 2, 3}, '{4, 5, 6}};\n"
                       "  endfunction\n"
                       "  logic [1:0] xi = 2'bx1;\n"
                       "  TD z;\n"
                       "  int w [0:1][2:0];\n"
                       "  int q [3];\n"
                       "  int o [3];\n"
                       "  initial begin\n"
                       "    z = fd();\n"
                       "    w = fd();\n"
                       "    q = fd()[1];\n"
                       "    o = fp()[2];\n"
                       "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", z[1][0], "
                       "z[0][2],\n"
                       "        w[0][2], w[1][0], fd()[0][1], q[0], q[2]);\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", fp()[2][0], "
                       "fp()[xi][0],\n"
                       "        fd()[5][0], fp()[1][3], o[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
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

}  // namespace
