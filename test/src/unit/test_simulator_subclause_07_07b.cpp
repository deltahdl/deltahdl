#include <gtest/gtest.h>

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

}  // namespace
