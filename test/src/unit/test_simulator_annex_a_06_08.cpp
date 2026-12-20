#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(LoopSyntaxSimulation, ForCompoundAssignStep) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] total;\n"
      "  initial begin\n"
      "    total = 8'd0;\n"
      "    for (int i = 0; i < 10; i += 2)\n"
      "      total = total + 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f, "total");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 5u);
}

TEST(LoopSyntaxSimulation, ForPreDecrementStep) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] last;\n"
      "  initial begin\n"
      "    last = 8'd0;\n"
      "    for (int i = 5; i > 0; --i)\n"
      "      last = i[7:0];\n"
      "  end\n"
      "endmodule\n",
      f, "last");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(LoopSyntaxSimulation, ForPreIncrementStep) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] total;\n"
      "  initial begin\n"
      "    total = 8'd0;\n"
      "    for (int i = 0; i < 5; ++i)\n"
      "      total = total + 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f, "total");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 5u);
}

TEST(LoopSyntaxSimulation, RepeatLoop) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] total;\n"
      "  initial begin\n"
      "    total = 8'd0;\n"
      "    repeat (3) total = total + 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f, "total");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 3u);
}

TEST(LoopSyntaxSimulation, WhileLoop) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    while (x < 5) x = x + 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 5u);
}

TEST(LoopSyntaxSimulation, DoWhileRunsAtLeastOnce) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd10;\n"
      "    do x = x + 8'd1; while (x < 5);\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 11u);
}

TEST(LoopSyntaxSimulation, ForeverWithBreak) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    x = 8'd0;\n"
      "    forever begin\n"
      "      x = x + 8'd1;\n"
      "      if (x == 8'd7) break;\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 7u);
}

TEST(LoopSyntaxSimulation, ForeachIteratesEachElement) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] count;\n"
      "  int arr [0:3];\n"
      "  initial begin\n"
      "    count = 8'd0;\n"
      "    foreach (arr[i]) count = count + 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 4u);
}

TEST(LoopSyntaxSimulation, ForMultipleInitsAndSteps) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] total;\n"
      "  logic [7:0] i;\n"
      "  logic [7:0] j;\n"
      "  initial begin\n"
      "    total = 8'd0;\n"
      "    for (i = 0, j = 10; i < j; i = i + 1, j = j - 1)\n"
      "      total = total + 8'd1;\n"
      "  end\n"
      "endmodule\n",
      f, "total");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 5u);
}

TEST(LoopSyntaxSimulation, ForVariableOfATypeReference) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module m;\n"
      "  int x, s;\n"
      "  initial begin\n"
      "    s = 0;\n"
      "    for (var type(x) i = -2; i < 1; i++) s += i;\n"
      "  end\n"
      "endmodule\n",
      f, "s");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xFFFFFFFDu);
}

TEST(LoopSyntaxSimulation, AForeachArrayNamedThroughAPrefixIsIterated) {
  SimFixture f;
  auto out = RunCapture(
      "class C;\n"
      "  static int tab[2] = '{4, 5};\n"
      "  int arr[3] = '{1, 2, 3};\n"
      "  function void f;\n"
      "    int n = 0;\n"
      "    foreach (this.arr[i]) n += this.arr[i];\n"
      "    $display(\"t %0d\", n);\n"
      "  endfunction\n"
      "endclass\n"
      "package pkg;\n"
      "  int mem[4];\n"
      "endpackage\n"
      "module u;\n"
      "  int arr[3];\n"
      "endmodule\n"
      "module m;\n"
      "  u u();\n"
      "  initial begin\n"
      "    automatic C c = new;\n"
      "    automatic int n = 0;\n"
      "    c.f();\n"
      "    foreach (C::tab[i]) n += C::tab[i];\n"
      "    $display(\"c %0d\", n);\n"
      "    n = 0;\n"
      "    foreach (pkg::mem[i]) n++;\n"
      "    $display(\"p %0d\", n);\n"
      "    foreach (u.arr[i]) u.arr[i] = i + 7;\n"
      "    $display(\"h %0d %0d\", u.arr[0], u.arr[2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "t 6\nc 9\np 4\nh 7 9\n");
}

static std::string ForeachOverABaseArray(std::string_view loop) {
  SimFixture f;
  return RunCapture(std::format("class B;\n"
                                "  int arr[3] = '{{1, 2, 3}};\n"
                                "endclass\n"
                                "class D extends B;\n"
                                "  function void f;\n"
                                "    int n = 0;\n"
                                "    {}\n"
                                "    $display(\"%0d %0d\", n, arr[1]);\n"
                                "  endfunction\n"
                                "endclass\n"
                                "module m;\n"
                                "  initial begin\n"
                                "    automatic D d = new;\n"
                                "    d.f();\n"
                                "  end\n"
                                "endmodule\n",
                                loop),
                    f);
}

TEST(LoopSyntaxSimulation, AForeachOverASuperArrayIteratesTheBase) {
  EXPECT_EQ(ForeachOverABaseArray("foreach (super.arr[i]) n += super.arr[i]; "
                                  "super.arr[1] = 8;"),
            "6 8\n");
}

TEST(LoopSyntaxSimulation,
     DISABLED_AForeachOverAThisSuperArrayIteratesTheBase) {
  EXPECT_EQ(ForeachOverABaseArray("foreach (this.super.arr[i]) n++;"), "3 2\n");
}

TEST(LoopSyntaxSimulation, AForeachOverAUnitScopedArrayIsIterated) {
  SimFixture f;
  auto out = RunCapture(
      "int um[5];\n"
      "module m;\n"
      "  initial begin\n"
      "    automatic int n = 0;\n"
      "    foreach ($unit::um[i]) n++;\n"
      "    $display(\"u %0d\", n);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "u 5\n");
}

TEST(LoopSyntaxSimulation, AForeachOverAUnitScopedArrayPassesANearerOne) {
  SimFixture f;
  EXPECT_EQ(RunCapture("int a[5] = '{1, 2, 3, 4, 5};\n"
                       "module m;\n"
                       "  int a[2];\n"
                       "  class C;\n"
                       "    int a[3];\n"
                       "    function void f();\n"
                       "      int n = 0, k = 0;\n"
                       "      foreach ($unit::a[i]) n += $unit::a[i];\n"
                       "      foreach (a[i]) k++;\n"
                       "      $display(\"c %0d %0d\", n, k);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C o = new;\n"
                       "  initial begin\n"
                       "    automatic int n = 0, k = 0;\n"
                       "    foreach ($unit::a[i]) n += $unit::a[i];\n"
                       "    foreach (a[i]) k++;\n"
                       "    $display(\"m %0d %0d\", n, k);\n"
                       "    o.f();\n"
                       "    begin\n"
                       "      automatic int a[4];\n"
                       "      automatic int n = 0, k = 0;\n"
                       "      foreach ($unit::a[i]) n += $unit::a[i];\n"
                       "      foreach (a[i]) k++;\n"
                       "      $display(\"l %0d %0d\", n, k);\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "m 15 2\nc 15 3\nl 15 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(LoopSyntaxSimulation, AForeachOverAUnitScopedArrayOfEveryKindIsIterated) {
  SimFixture f;
  EXPECT_EQ(RunCapture("int q[$] = '{7, 8};\n"
                       "int d[] = '{4, 5, 6};\n"
                       "int h[int] = '{3: 30, 9: 90};\n"
                       "int w[2][3];\n"
                       "module m;\n"
                       "  initial begin\n"
                       "    automatic int a = 0, b = 0, c = 0, e = 0;\n"
                       "    foreach ($unit::q[i]) a += $unit::q[i];\n"
                       "    foreach ($unit::d[i]) b += $unit::d[i];\n"
                       "    foreach ($unit::h[i]) c += i;\n"
                       "    foreach ($unit::w[i, j]) e += 10 * i + j;\n"
                       "    $display(\"%0d %0d %0d %0d\", a, b, c, e);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "15 15 12 36\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(LoopSyntaxSimulation, AForeachOverAnArrayNamedFromTheRootIsIterated) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  int arr[2];\n"
                       "endmodule\n"
                       "module s;\n"
                       "  leaf m();\n"
                       "  initial begin\n"
                       "    automatic int n = 0, k = 0;\n"
                       "    foreach ($root.m.arr[i]) n += i + 1;\n"
                       "    foreach (m.arr[i]) k += i + 1;\n"
                       "    $display(\"s %0d %0d\", n, k);\n"
                       "  end\n"
                       "endmodule\n"
                       "module m;\n"
                       "  int arr[4];\n"
                       "  s u();\n"
                       "  initial begin\n"
                       "    automatic int n = 0;\n"
                       "    #1;\n"
                       "    foreach ($root.m.u.m.arr[i]) n += i + 1;\n"
                       "    $display(\"m %0d\", n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "s 10 3\nm 3\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
