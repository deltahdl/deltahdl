#include <gtest/gtest.h>

#include <array>
#include <cstdint>
#include <string>

#include "fixture_simulator.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ForeachDimensionSim, APackedVectorIsWalkedFromItsLeftBound) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  int order;\n"
      "  initial begin\n"
      "    order = 0;\n"
      "    foreach (v[i]) order = order * 10 + i;\n"
      "  end\n"
      "endmodule\n",
      f, "order");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 76543210u);
}

TEST(ForeachDimensionSim, AnAscendingPackedVectorIsWalkedFromItsLeftBound) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [1:4] u;\n"
      "  int order;\n"
      "  initial begin\n"
      "    order = 0;\n"
      "    foreach (u[i]) order = order * 10 + i;\n"
      "  end\n"
      "endmodule\n",
      f, "order");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1234u);
}

TEST(ForeachDimensionSim, EachUnpackedDimensionIsWalkedFromItsLeftBound) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int A [3:1][2];\n"
      "  longint order;\n"
      "  initial begin\n"
      "    order = 0;\n"
      "    foreach (A[i, j]) order = order * 100 + i * 10 + j;\n"
      "  end\n"
      "endmodule\n",
      f, "order");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 303120211011u);
}

TEST(ForeachDimensionSim, ThePackedDimensionsFollowTheUnpackedOnes) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit [3:0][2:1] B [5:1][4];\n"
      "  int n, first, last;\n"
      "  initial begin\n"
      "    n = 0;\n"
      "    foreach (B[q, r, , s]) begin\n"
      "      if (n == 0) first = q * 100 + r * 10 + s;\n"
      "      last = q * 100 + r * 10 + s;\n"
      "      n++;\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* n = f.ctx.FindVariable("n");
  auto* first = f.ctx.FindVariable("first");
  auto* last = f.ctx.FindVariable("last");
  ASSERT_NE(n, nullptr);
  ASSERT_NE(first, nullptr);
  ASSERT_NE(last, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 40u);
  EXPECT_EQ(first->value.ToUint64(), 502u);
  EXPECT_EQ(last->value.ToUint64(), 131u);
}

TEST(ForeachDimensionSim, TheSecondVariableWalksTheElementsPackedDimension) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [7:0] M [2];\n"
      "  longint order;\n"
      "  initial begin\n"
      "    order = 0;\n"
      "    foreach (M[i, j]) order = order * 10 + j;\n"
      "  end\n"
      "endmodule\n",
      f, "order");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 7654321076543210u);
}

TEST(ForeachDimensionSim, AFunctionBodyWalksTheDeclaredIndices) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int A [3:1];\n"
      "  function int f();\n"
      "    int order;\n"
      "    order = 0;\n"
      "    foreach (A[i]) order = order * 10 + i;\n"
      "    return order;\n"
      "  endfunction\n"
      "  int x;\n"
      "  initial x = f();\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 321u);
}

TEST(ForeachDimensionSim, AFunctionBodyWalksAPackedVectorFromItsLeftBound) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  function int f();\n"
      "    int order;\n"
      "    order = 0;\n"
      "    foreach (v[i]) order = order * 10 + i;\n"
      "    return order;\n"
      "  endfunction\n"
      "  int x;\n"
      "  initial x = f();\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 76543210u);
}

TEST(ForeachDimensionSim, AFunctionBodyNestsOverEveryNamedDimension) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  bit [3:0][2:1] B [5:1][4];\n"
      "  function int f();\n"
      "    int n, first, last;\n"
      "    n = 0;\n"
      "    foreach (B[q, r, , s]) begin\n"
      "      if (n == 0) first = q * 100 + r * 10 + s;\n"
      "      last = q * 100 + r * 10 + s;\n"
      "      n++;\n"
      "    end\n"
      "    return n * 1000000 + first * 1000 + last;\n"
      "  endfunction\n"
      "  int x;\n"
      "  initial x = f();\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 40502131u);
}

TEST(ForeachDimensionSim, ADescendingPropertyIsWalkedFromItsLeftBound) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "class C;\n"
      "  int p[3:1];\n"
      "  function int walk();\n"
      "    int order;\n"
      "    order = 0;\n"
      "    foreach (p[i]) order = order * 10 + i;\n"
      "    return order;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C c;\n"
      "  int x;\n"
      "  initial begin c = new; x = c.walk(); end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 321u);
}

TEST(ForeachDimensionSim, ADescendingPropertyIsWalkedDownThroughAHandle) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "class C;\n"
      "  int p[3:1];\n"
      "endclass\n"
      "module t;\n"
      "  C c;\n"
      "  int order;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    order = 0;\n"
      "    foreach (c.p[i]) order = order * 10 + i;\n"
      "  end\n"
      "endmodule\n",
      f, "order");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 321u);
}

TEST(ForeachDimensionSim, EachDimensionOfAPropertyIsWalkedFromItsLeftBound) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "class C;\n"
      "  int g[2:1][2];\n"
      "  function int walk();\n"
      "    int order;\n"
      "    order = 0;\n"
      "    foreach (g[i, j]) order = order * 100 + i * 10 + j;\n"
      "    return order;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C c;\n"
      "  int x;\n"
      "  initial begin c = new; x = c.walk(); end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 20211011u);
}

TEST(ForeachDimensionSim, ADescendingStructureMemberIsWalkedFromItsLeftBound) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct { int v[3:1]; } s_t;\n"
      "  s_t s;\n"
      "  int order;\n"
      "  initial begin\n"
      "    order = 0;\n"
      "    foreach (s.v[i]) order = order * 10 + i;\n"
      "  end\n"
      "endmodule\n",
      f, "order");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 321u);
}

TEST(ForeachDimensionSim, AFunctionBodyWalksADescendingStructureMemberDown) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct { int v[3:1]; } s_t;\n"
      "  s_t s;\n"
      "  function int f();\n"
      "    int order;\n"
      "    order = 0;\n"
      "    foreach (s.v[i]) order = order * 10 + i;\n"
      "    return order;\n"
      "  endfunction\n"
      "  int x;\n"
      "  initial x = f();\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 321u);
}

TEST(ForeachLoopVariableSim, LoopVariableOfAnArrayOrQueueIsSignedInt) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a [-2:2];\n"
      "  int q [$] = '{1, 2};\n"
      "  int r = 0;\n"
      "  initial begin\n"
      "    foreach (a[i]) if (i < 0) r += 10;\n"
      "    foreach (q[i]) if (i - 1 < 0) r += 1;\n"
      "  end\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 21u);
}

TEST(ForeachLoopVariableSim, LoopVariableInAFunctionIsSignedInt) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int a [-2:2];\n"
      "  int q [$] = '{1, 2};\n"
      "  int r;\n"
      "  function automatic int count();\n"
      "    int c = 0;\n"
      "    foreach (a[i]) if (i < 0) c += 10;\n"
      "    foreach (q[i]) if (i - 1 < 0) c += 1;\n"
      "    return c;\n"
      "  endfunction\n"
      "  initial r = count();\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 21u);
}

TEST(ForeachLoopVariableSim, ForeachOverAStringInAFunctionStepsPerCharacter) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int r;\n"
      "  function automatic int f(string s);\n"
      "    int c = 0;\n"
      "    foreach (s[i]) c++;\n"
      "    return c;\n"
      "  endfunction\n"
      "  initial r = f(\"ab\");\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(ForeachLoopVariableSim, SecondLoopVariableOverAQueueOfArraysInAFunction) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int r [$][2];\n"
      "  int s;\n"
      "  function automatic int sum();\n"
      "    int t = 0;\n"
      "    foreach (r[k, j]) t += r[k][j] * (j + 1);\n"
      "    return t;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    r.push_back('{1, 2});\n"
      "    r.push_back('{3, 4});\n"
      "    s = sum();\n"
      "  end\n"
      "endmodule\n",
      f, "s");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 16u);
}

TEST(ForeachLoopExampleSim, TheWordsExamplePrintsEachIndexAndValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string words [2] = '{ \"hello\", \"world\" };\n"
                       "  initial\n"
                       "    foreach( words[j] )\n"
                       "      $display( j , words[j] );\n"
                       "endmodule\n",
                       f),
            "          0hello\n          1world\n");
}

TEST(ForeachLoopExampleSim, TheProdExampleInitializesEveryElement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int prod [1:8] [1:3];\n"
                 "  int s;\n"
                 "  initial begin\n"
                 "    foreach( prod[k, m] )\n"
                 "      prod[k][m] = k * m;\n"
                 "    foreach (prod[k, m]) s += prod[k][m];\n"
                 "    $display(\"%0d %0d %0d\", prod[1][1], prod[8][3], s);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 24 216\n");
}

TEST(ForeachLoopExampleSim, TheFirstCardinalityExampleNestsIOutsideK) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int A [2][3][4];\n"
          "  initial begin\n"
          "    foreach( A [ i, j, k ] ) $write(\"%0d%0d%0d \", i, j, k);\n"
          "    $display;\n"
          "  end\n"
          "endmodule\n",
          f),
      "000 001 002 003 010 011 012 013 020 021 022 023 100 101 102 103 110 111 "
      "112 113 120 121 122 123 \n");
}

TEST(ForeachLoopExampleSim, TheSecondCardinalityExampleSkipsTheThirdIndex) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  bit [3:0][2:1] B [5:1][4];\n"
                 "  int n;\n"
                 "  initial begin\n"
                 "    foreach( B [ q, r, , s ] ) begin\n"
                 "      if (n < 3 || n > 36) $write(\"%0d%0d%0d \", q, r, s);\n"
                 "      n++;\n"
                 "    end\n"
                 "    $display(\"%0d\", n);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "502 501 512 121 132 131 40\n");
}

TEST(ForeachLoopLifetimeSim, ALoopVariableIsAutomaticInAStaticTask) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a [3];\n"
                       "  task static walk;\n"
                       "    foreach (a[i])\n"
                       "      #1 $display(\"%0d\", i);\n"
                       "  endtask\n"
                       "  initial fork\n"
                       "    walk;\n"
                       "    walk;\n"
                       "  join\n"
                       "endmodule\n",
                       f),
            "0\n0\n1\n1\n2\n2\n");
}

TEST(ForeachLoopVariableSim, LaterLoopVariablesStepThroughAFixedArraysQueues) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  typedef int q_t [$];\n"
                "  int x [3][$];\n"
                "  int d [2:0][];\n"
                "  q_t z [2];\n"
                "  int w [2][$][$];\n"
                "  int n, m, k2, p, c;\n"
                "  function automatic int sum(int a [3][$]);\n"
                "    int s = 0;\n"
                "    foreach (a[i, j]) s = s * 10 + a[i][j];\n"
                "    return s;\n"
                "  endfunction\n"
                "  initial begin\n"
                "    x[2].push_back(9); x[2].push_back(8); x[1].push_back(4);\n"
                "    d[2] = new[1]; d[0] = new[2];\n"
                "    d[2][0] = 1; d[0][0] = 2; d[0][1] = 3;\n"
                "    z[1].push_back(6); z[1].push_back(7);\n"
                "    w[1].push_back('{3, 4}); w[1].push_back('{5});\n"
                "    foreach (x[i, j]) $write(\"%0d%0d \", i, j);\n"
                "    foreach (x[i, j]) n = n * 10 + x[i][j];\n"
                "    foreach (d[i, j]) m = m * 10 + d[i][j];\n"
                "    foreach (z[i, j]) k2 = k2 * 10 + z[i][j];\n"
                "    foreach (w[i, j, k]) p = p * 10 + w[i][j][k];\n"
                "    foreach (x[i, j]) begin\n"
                "      if (x[i][j] == 4) break;\n"
                "      c++;\n"
                "    end\n"
                "    $display(\"%0d %0d %0d %0d %0d %0d\", n, m, k2, p, c,\n"
                "             sum(x));\n"
                "  end\n"
                "endmodule\n",
                f),
            "10 20 21 498 123 67 345 0 498\n");
}

TEST(ForeachDimensionSim,
     TheVariableAfterAVariableSizeDimensionWalksItsPacked) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  logic [1:0] q [$];\n"
          "  logic [0:1] d [];\n"
          "  logic [1:0] a [int];\n"
          "  initial begin\n"
          "    q.push_back(2'b01); q.push_back(2'b10);\n"
          "    d = new[2]; d[0] = 2'b10; d[1] = 2'b01;\n"
          "    a[7] = 2'b01; a[5] = 2'b10;\n"
          "    foreach (q[j, b]) $write(\"%0d%0d:%b \", j, b, q[j][b]);\n"
          "    $display;\n"
          "    foreach (d[j, b]) $write(\"%0d%0d:%b \", j, b, d[j][b]);\n"
          "    $display;\n"
          "    foreach (a[k, b]) $write(\"%0d%0d:%b \", k, b, a[k][b]);\n"
          "    $display;\n"
          "  end\n"
          "endmodule\n",
          f),
      "01:0 00:1 11:1 10:0 \n00:1 01:0 10:0 11:1 \n51:1 50:0 71:0 70:1 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachDimensionSim, PackedDimensionsFollowEveryVariableSizeLevel) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  bit [1:0][0:1] q2 [$];\n"
                 "  logic [1:0] qq [$][$] = '{'{2'b10}, '{2'b01}};\n"
                 "  logic [1:0] fa [2][$];\n"
                 "  logic [1:0] aq [int][$];\n"
                 "  initial begin\n"
                 "    q2.push_back(4'b1001);\n"
                 "    fa[0].push_back(2'b10); fa[1].push_back(2'b01);\n"
                 "    aq[3].push_back(2'b10);\n"
                 "    foreach (q2[j, k, m])\n"
                 "      $write(\"%0d%0d%0d:%b \", j, k, m, q2[j][k][m]);\n"
                 "    foreach (q2[j, , m]) $write(\"%0d%0d \", j, m);\n"
                 "    $display;\n"
                 "    foreach (qq[i, j, b])\n"
                 "      $write(\"%0d%0d%0d:%b \", i, j, b, qq[i][j][b]);\n"
                 "    $display;\n"
                 "    foreach (fa[i, j, b])\n"
                 "      $write(\"%0d%0d%0d:%b \", i, j, b, fa[i][j][b]);\n"
                 "    $display;\n"
                 "    foreach (aq[k, j, b])\n"
                 "      $write(\"%0d%0d%0d:%b \", k, j, b, aq[k][j][b]);\n"
                 "    $display;\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "010:1 011:0 000:0 001:1 00 01 \n"
      "001:1 000:0 101:0 100:1 \n"
      "001:1 000:0 101:0 100:1 \n"
      "301:1 300:0 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachDimensionSim, ASkippedVariableSizeDimensionIsNotIterated) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [1:0] q [$];\n"
                       "  logic [1:0] fa [2][$];\n"
                       "  initial begin\n"
                       "    q.push_back(2'b01); q.push_back(2'b10);\n"
                       "    fa[0].push_back(2'b00); fa[1].push_back(2'b11);\n"
                       "    foreach (q[, b]) $write(\"%0d \", b);\n"
                       "    foreach (fa[i, , b]) $write(\"%0d%0d \", i, b);\n"
                       "    $display;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 0 01 00 11 10 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachDimensionSim,
     AFunctionWalksThePackedDimensionsOfVariableSizeLevels) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  function automatic string f();\n"
          "    logic [1:0] q [$];\n"
          "    logic [1:0] a [int];\n"
          "    logic [1:0] qq [$][$];\n"
          "    logic [1:0] aq [int][$];\n"
          "    string s;\n"
          "    q.push_back(2'b01); q.push_back(2'b10);\n"
          "    a[7] = 2'b01;\n"
          "    qq.push_back(q);\n"
          "    aq[3].push_back(2'b10);\n"
          "    foreach (q[j, b]) s = {s, $sformatf(\"%0d%0d:%b \", j, b, "
          "q[j][b])};\n"
          "    foreach (a[k, b]) s = {s, $sformatf(\"%0d%0d:%b \", k, b, "
          "a[k][b])};\n"
          "    foreach (qq[i, j, b]) s = {s, $sformatf(\"%0d%0d%0d \", i, j, "
          "b)};\n"
          "    foreach (aq[k, j, b]) s = {s, $sformatf(\"%0d%0d%0d \", k, j, "
          "b)};\n"
          "    foreach (q[, b]) s = {s, $sformatf(\"%0d \", b)};\n"
          "    return s;\n"
          "  endfunction\n"
          "  logic [1:0] fa [2][$];\n"
          "  function automatic string g();\n"
          "    string s;\n"
          "    foreach (fa[i, j, b]) s = {s, $sformatf(\"%0d%0d%0d:%b \", i, "
          "j, b, fa[i][j][b])};\n"
          "    foreach (fa[i, , b]) s = {s, $sformatf(\"%0d%0d \", i, b)};\n"
          "    return s;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    fa[0].push_back(2'b11); fa[1].push_back(2'b10);\n"
          "    $display(\"%s\", f());\n"
          "    $display(\"%s\", g());\n"
          "  end\n"
          "endmodule\n",
          f),
      "01:0 00:1 11:1 10:0 71:0 70:1 001 000 011 010 301 300 1 0 \n"
      "001:1 000:1 101:1 100:0 01 00 11 10 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachDimensionSim,
     AClassPropertysVariableSizeLevelsLeadToItsPackedDims) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  typedef logic [0:1] t2;\n"
          "  logic [1:0] q [$];\n"
          "  logic [1:0] fa [2][$];\n"
          "  logic [1:0] a [int];\n"
          "  t2 tq [$];\n"
          "  logic [1:0] qq [$][$];\n"
          "  static logic [0:1] sq [$];\n"
          "endclass\n"
          "class P #(int W = 3);\n"
          "  logic [W-1:0] q [$];\n"
          "  logic [0:W-1] fa [2][$];\n"
          "endclass\n"
          "module m;\n"
          "  C c = new;\n"
          "  P #(2) p = new;\n"
          "  function automatic string f();\n"
          "    string s = \"\";\n"
          "    foreach (c.tq[j, b]) s = {s, $sformatf(\"%0d%0d:%b \", j, b, "
          "c.tq[j][b])};\n"
          "    foreach (p.fa[i, j, b]) s = {s, $sformatf(\"%0d%0d%0d \", i, j, "
          "b)};\n"
          "    return s;\n"
          "  endfunction\n"
          "  initial begin\n"
          "    c.q.push_back(2'b01); c.fa[1].push_back(2'b10); c.a[4] = "
          "2'b10;\n"
          "    c.tq.push_back(2'b10); c.qq.push_back('{2'b10}); "
          "C::sq.push_back(2'b10);\n"
          "    p.q.push_back(2'b01); p.fa[1].push_back(2'b10);\n"
          "    foreach (c.q[j, b]) $write(\"%0d%0d:%b \", j, b, c.q[j][b]);\n"
          "    foreach (c.fa[i, j, b]) $write(\"%0d%0d%0d:%b \", i, j, b, "
          "c.fa[i][j][b]);\n"
          "    foreach (c.a[k, b]) $write(\"%0d%0d:%b \", k, b, c.a[k][b]);\n"
          "    $display;\n"
          "    foreach (c.tq[j, b]) $write(\"%0d%0d:%b \", j, b, c.tq[j][b]);\n"
          "    foreach (c.qq[i, j, b]) $write(\"%0d%0d%0d:%b \", i, j, b, "
          "c.qq[i][j][b]);\n"
          "    foreach (C::sq[j, b]) $write(\"%0d%0d:%b \", j, b, "
          "C::sq[j][b]);\n"
          "    $display;\n"
          "    foreach (p.q[j, b]) $write(\"%0d%0d:%b \", j, b, p.q[j][b]);\n"
          "    foreach (p.fa[i, j, b]) $write(\"%0d%0d%0d:%b \", i, j, b, "
          "p.fa[i][j][b]);\n"
          "    $display(\"| %s\", f());\n"
          "  end\n"
          "endmodule\n",
          f),
      "01:0 00:1 101:1 100:0 41:1 40:0 \n"
      "00:1 01:0 001:1 000:0 00:1 01:0 \n"
      "01:0 00:1 100:1 101:0 | 00:1 01:0 100 101 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachDimensionSim, AnOmittedVariableLeavesItsDimensionUnwalked) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int w [2][3][$];\n"
                       "  int fa [2][$];\n"
                       "  int n1, n2, n3;\n"
                       "  function automatic int f(); int n = 0; foreach (w[i, "
                       ", ]) n++; return n; endfunction\n"
                       "  initial begin\n"
                       "    w[1][2].push_back(4); w[1][2].push_back(5); "
                       "fa[0].push_back(7);\n"
                       "    foreach (w[i, , ]) n1++;\n"
                       "    foreach (fa[i, ]) n2++;\n"
                       "    foreach (w[i, j, ]) n3++;\n"
                       "    $display(\"%0d %0d %0d %0d\", n1, n2, n3, f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 2 6 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachDimensionSim, EachVariableSizeLevelIsWalkedAndABreakLeavesThemAll) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int fa [2][$];\n"
                 "  int w [2][$][$];\n"
                 "  function automatic int walk(); int s = 0;\n"
                 "    foreach (w[i, j, k]) begin\n"
                 "      if (w[i][j][k] == 6) break;\n"
                 "      s = s * 10 + w[i][j][k];\n"
                 "    end\n"
                 "    return s;\n"
                 "  endfunction\n"
                 "  initial begin\n"
                 "    fa[1].push_back(3);\n"
                 "    w[1].push_back('{4, 5}); w[1].push_back('{6, 7});\n"
                 "    foreach (fa[i]) $write(\"%0d:%0d \", i, fa[i].size());\n"
                 "    foreach (w[i, j]) $write(\"%0d%0d:%0d \", i, j, "
                 "w[i][j].size());\n"
                 "    $display(\"%0d\", walk());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0:0 1:1 10:2 11:2 45\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct FinishCase {
  const char* src;
  uint64_t passes;
};

TEST(ForeachDimensionSim, AFinishInsideAVariableSizeLevelEndsTheWalk) {
  const std::array<FinishCase, 4> kCases = {
      {{.src = "module t;\n"
               "  logic [1:0] q [$];\n"
               "  int n;\n"
               "  initial begin\n"
               "    q.push_back(2'b01); q.push_back(2'b10);\n"
               "    foreach (q[j, b]) begin n++; if (b == 1) $finish; end\n"
               "  end\n"
               "endmodule\n",
        .passes = 1},
       {.src = "module t;\n"
               "  logic [1:0] qq [$][$];\n"
               "  int n;\n"
               "  initial begin\n"
               "    qq.push_back('{2'b10, 2'b01});\n"
               "    foreach (qq[i, j, b]) begin n++; if (b == 0) $finish; end\n"
               "  end\n"
               "endmodule\n",
        .passes = 2},
       {.src = "module t;\n"
               "  int fa [1][$];\n"
               "  int n;\n"
               "  initial begin\n"
               "    fa[0].push_back(5); fa[0].push_back(6);\n"
               "    foreach (fa[i, j]) begin n++; if (j == 0) $finish; end\n"
               "  end\n"
               "endmodule\n",
        .passes = 1},
       {.src = "module t;\n"
               "  int aa [int][int];\n"
               "  int n;\n"
               "  initial begin\n"
               "    aa[3][7] = 1; aa[3][8] = 2; aa[5][9] = 3;\n"
               "    foreach (aa[k, m]) begin n++; if (m == 7) $finish; end\n"
               "  end\n"
               "endmodule\n",
        .passes = 1}}};
  for (const FinishCase& c : kCases) {
    SimFixture f;
    auto* n = RunAndFindVar(c.src, f, "n");
    ASSERT_NE(n, nullptr) << c.src;
    EXPECT_EQ(n->value.ToUint64(), c.passes) << c.src;
  }
}

TEST(ForeachDimensionSim,
     AnAssociativeArrayOfAssociativeArraysWalksEachInnerKey) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  typedef enum {R, G, B} c_e;\n"
                "  int aa [int][int];\n"
                "  int as [int][string];\n"
                "  int au [int][bit [3:0]];\n"
                "  int ae [int][c_e];\n"
                "  int sa [string][int];\n"
                "  logic [1:0] la [int][int];\n"
                "  int n, n3;\n"
                "  function automatic int f();\n"
                "    int s = 0;\n"
                "    foreach (aa[k, m]) begin\n"
                "      if (m == 8) break;\n"
                "      s = s * 100 + k * 10 + m;\n"
                "    end\n"
                "    foreach (la[k, , b]) s++;\n"
                "    return s;\n"
                "  endfunction\n"
                "  initial begin\n"
                "    aa[3][7] = 1; aa[3][8] = 2; aa[5][9] = 3;\n"
                "    as[2][\"b\"] = 1; as[2][\"a\"] = 2;\n"
                "    au[1][4'hf] = 1;\n"
                "    ae[0][B] = 1; ae[0][G] = 1;\n"
                "    sa[\"x\"][2] = 1; sa[\"x\"][1] = 2;\n"
                "    la[1][4] = 2'b01; la[1][6] = 2'b10; la[2][0] = 2'b11;\n"
                "    foreach (aa[k, m]) $write(\"%0d%0d \", k, m);\n"
                "    foreach (as[k, m]) $write(\"%0d%s \", k, m);\n"
                "    foreach (au[k, m]) $write(\"%0d \", m);\n"
                "    foreach (ae[k, m]) $write(\"%s \", m.name());\n"
                "    foreach (sa[k, m]) $write(\"%s%0d \", k, m);\n"
                "    foreach (la[k, , b]) n++;\n"
                "    foreach (la[k, m, b]) $write(\"%0d%0d%0d \", k, m, "
                "la[k][m][b]);\n"
                "    foreach (aa[k, m]) begin if (m == 8) break; n3 += m; end\n"
                "    $display(\"| %0d %0d %0d\", n, n3, f());\n"
                "  end\n"
                "endmodule\n",
                f),
            "37 38 59 2a 2b 15 G B x1 x2 140 141 161 160 201 201 | 4 7 41\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachDimensionSim,
     AFunctionWalksEveryInnerKeyOfAnAssociativeArrayOfAssociativeArrays) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int aa [int][int];\n"
                       "  function automatic int f();\n"
                       "    int s = 0;\n"
                       "    foreach (aa[k, m]) s = s * 100 + k * 10 + m;\n"
                       "    return s;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    aa[3][7] = 1; aa[3][8] = 2; aa[5][9] = 3;\n"
                       "    $display(\"%0d\", f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "373859\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ForeachDimensionSim, AStructureMemberIsWalkedOverEveryDimension) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  typedef struct {\n"
                "    int m [2][3]; logic [3:0] p [2]; logic [1:0][3:0] w [2];\n"
                "    int d [1:0][-1:1];\n"
                "  } s_t;\n"
                "  s_t st;\n"
                "  string s;\n"
                "  int n;\n"
                "  function automatic string walk();\n"
                "    string r = \"\";\n"
                "    foreach (st.m[i, j]) r = {r, $sformatf(\"%0d%0d \", i, "
                "j)};\n"
                "    return r;\n"
                "  endfunction\n"
                "  initial begin\n"
                "    s = \"\";\n"
                "    foreach (st.m[, j]) s = {s, $sformatf(\"%0d\", j)};\n"
                "    foreach (st.p[i, j]) s = {s, $sformatf(\" %0d%0d\", i, "
                "j)};\n"
                "    foreach (st.d[i, j]) s = {s, $sformatf(\" %0d%0d\", i, "
                "j)};\n"
                "    n = 0;\n"
                "    foreach (st.w[i, j, k]) n++;\n"
                "    $display(\"%s\", s);\n"
                "    $display(\"%s| %0d\", walk(), n);\n"
                "  end\n"
                "endmodule\n",
                f),
            "012 03 02 01 00 13 12 11 10 1-1 10 11 0-1 00 01\n"
            "00 01 02 10 11 12 | 16\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr const char* kStagedForeachTypes =
    "typedef logic [5:2] nib_t;\n"
    "typedef logic [1:0][3:0] pair_t;\n"
    "typedef nib_t [2:1] r_t;\n";

TEST(ForeachDimensionSim, AVariableWalksEveryStageOfItsTypedef) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                std::string(kStagedForeachTypes) +
                    "module t;\n"
                    "  pair_t [1:0] vq [2];\n"
                    "  r_t z [3];\n"
                    "  int c;\n"
                    "  initial begin\n"
                    "    c = 0; foreach (vq[i, j, k, l]) c++; $write(\"%0d \", "
                    "c);\n"
                    "    c = 0; foreach (z[i, j, k]) c++; $display(\"%0d\", "
                    "c);\n"
                    "    foreach (vq[i, j, k, l]) if (i == 0 && j == 1 && k == "
                    "0) $write(\"%0d\", l);\n"
                    "    $display(\"\");\n"
                    "    foreach (z[i, j, k]) if (i == 2 && j == 1) "
                    "$write(\"%0d\", k);\n"
                    "    $display(\"\");\n"
                    "  end\n"
                    "endmodule\n",
                f),
            "32 24\n3210\n5432\n");
}

TEST(ForeachDimensionSim, AMemberWalksEveryStageOfItsTypedef) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          std::string(kStagedForeachTypes) +
              "typedef struct {\n"
              "  pair_t [1:0] q [2]; nib_t n [2]; nib_t [2:1] r [2];\n"
              "  logic [1:0][3:0] w [2]; nib_t nm;\n"
              "} s_t;\n"
              "module t;\n"
              "  s_t st;\n"
              "  int c;\n"
              "  initial begin\n"
              "    c = 0; foreach (st.n[i, j]) c++; $write(\"%0d \", c);\n"
              "    c = 0; foreach (st.q[i, j, k, l]) c++; $write(\"%0d \", "
              "c);\n"
              "    c = 0; foreach (st.r[i, j, k]) c++; $write(\"%0d \", c);\n"
              "    c = 0; foreach (st.w[i, j, k]) c++; $write(\"%0d \", c);\n"
              "    c = 0; foreach (st.nm[j]) c++; $display(\"%0d\", c);\n"
              "    foreach (st.n[i, j]) if (i == 0) $write(\"%0d\", j);\n"
              "    $display(\"\");\n"
              "    foreach (st.q[i, j, k, l]) if (i == 1 && j == 0 && k == 1) "
              "$write(\"%0d\", l);\n"
              "    $display(\"\");\n"
              "    foreach (st.r[i, j, k]) if (i == 0 && j == 1) "
              "$write(\"%0d\", k);\n"
              "    $display(\"\");\n"
              "  end\n"
              "endmodule\n",
          f),
      "8 32 16 16 4\n5432\n3210\n5432\n");
}

TEST(ForeachDimensionSim, AMemberReachedAnyWayWalksTheStagesOfItsType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef logic [5:2] nib_t;\n"
                       "typedef struct { nib_t n [2]; } us_t;\n"
                       "us_t ust;\n"
                       "package pk;\n"
                       "  typedef logic [5:2] pnib_t;\n"
                       "  typedef struct { pnib_t n [2]; } ps2_t;\n"
                       "  ps2_t pst;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  class C; us_t s; endclass\n"
                       "  C c = new;\n"
                       "  int k;\n"
                       "  initial begin\n"
                       "    k = 0; foreach (ust.n[i, j]) k++; $write(\"%0d \", "
                       "k);\n"
                       "    k = 0; foreach (c.s.n[i, j]) k++; $write(\"%0d \", "
                       "k);\n"
                       "    k = 0; foreach (pk::pst.n[i, j]) k++; "
                       "$display(\"%0d\", k);\n"
                       "    foreach (c.s.n[i, j]) if (i == 1) $write(\"%0d\", "
                       "j);\n"
                       "    $display(\"\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "8 8 8\n5432\n");
}

TEST(ForeachLoopVariableSim, ForeachOverAStringMemberStepsPerCharacter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef struct { string s; } in_t;\n"
                 "typedef struct { string s; string e; in_t in; int d []; } "
                 "s_t;\n"
                 "package pk;\n"
                 "  typedef struct { string s; } ps_t;\n"
                 "  ps_t ps;\n"
                 "endpackage\n"
                 "module t;\n"
                 "  class C; s_t st; endclass\n"
                 "  s_t st;\n"
                 "  C c = new;\n"
                 "  int n [6];\n"
                 "  function automatic int count();\n"
                 "    int k = 0;\n"
                 "    foreach (st.in.s[i]) k++;\n"
                 "    return k;\n"
                 "  endfunction\n"
                 "  initial begin\n"
                 "    st.s = \"abc\"; st.e = \"\"; st.in.s = \"xy\"; st.d = "
                 "new[2];\n"
                 "    c.st.s = \"wxyz\"; pk::ps.s = \"pqrst\";\n"
                 "    foreach (st.s[i]) n[0]++;\n"
                 "    foreach (st.e[i]) n[1]++;\n"
                 "    foreach (st.in.s[i]) n[2]++;\n"
                 "    foreach (c.st.s[i]) n[3]++;\n"
                 "    foreach (pk::ps.s[i]) n[4]++;\n"
                 "    foreach (st.d[i]) n[5]++;\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", n[0], n[1], "
                 "n[2], n[3],\n"
                 "             n[4], n[5], count());\n"
                 "    foreach (st.s[i]) $write(\"%0d%s\", i, st.s[i]);\n"
                 "    $display(\"\");\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3 0 2 4 5 2 2\n0a1b2c\n");
}

}  // namespace
