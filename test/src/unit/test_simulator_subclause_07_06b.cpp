#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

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

}  // namespace
