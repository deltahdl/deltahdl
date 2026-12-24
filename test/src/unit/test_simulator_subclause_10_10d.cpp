#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

void ExpectPrinted(const std::string& src, const std::string& expected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), expected);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypedConcatItemSim, ACastToAFixedSizeArrayGivesEachElement) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  typedef struct { int m [3]; } s_t;\n"
      "  class C;\n"
      "    int g [3];\n"
      "  endclass\n"
      "  logic [63:0] bits = {32'd7, 32'd8};\n"
      "  int q [$];\n"
      "  int d [];\n"
      "  int f [3];\n"
      "  int i [3] = {row_t'(64'h00000001_00000002), 3};\n"
      "  s_t s;\n"
      "  C o = new;\n"
      "  initial begin\n"
      "    q = {row_t'(bits), 5};\n"
      "    $display(\"%p\", q);\n"
      "    d = {5, row_t'(bits)};\n"
      "    $display(\"%p\", d);\n"
      "    f = {row_t'(bits), 5};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "    s.m = {5, row_t'(bits)};\n"
      "    $display(\"%0d %0d %0d\", s.m[0], s.m[1], s.m[2]);\n"
      "    o.g = {row_t'(bits), 5};\n"
      "    $display(\"%0d %0d %0d\", o.g[0], o.g[1], o.g[2]);\n"
      "    q <= {row_t'(bits), row_t'(bits)};\n"
      "    f <= {5, row_t'(bits)};\n"
      "    #1 $display(\"%p %0d %0d %0d\", q, f[0], f[1], f[2]);\n"
      "    $display(\"%0d %0d %0d\", i[0], i[1], i[2]);\n"
      "  end\n"
      "endmodule\n",
      "'{7, 8, 5}\n"
      "'{5, 7, 8}\n"
      "7 8 5\n"
      "5 7 8\n"
      "7 8 5\n"
      "'{7, 8, 7, 8} 5 7 8\n"
      "1 2 3\n");
}

TEST(TypedConcatItemSim, ACastToAQueueOrADynamicArrayFillsAFixedSizeArray) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int iq_t [$];\n"
      "  typedef int da_t [];\n"
      "  logic [63:0] bits = {32'd7, 32'd8};\n"
      "  int f [3];\n"
      "  initial begin\n"
      "    f = {iq_t'(bits), 5};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "    f = {5, da_t'(bits)};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "  end\n"
      "endmodule\n",
      "7 8 5\n"
      "5 7 8\n");
}

TEST(TypedConcatItemSim, ACastToAnArrayOfRowsGivesEachRow) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int mat_t [2][2];\n"
      "  typedef int rows_t [$][2];\n"
      "  logic [127:0] bits = {32'd1, 32'd2, 32'd3, 32'd4};\n"
      "  int r [2] = '{5, 6};\n"
      "  int w [$][2];\n"
      "  int f [3][2];\n"
      "  task show();\n"
      "    $write(\"%0d:\", w.size());\n"
      "    for (int i = 0; i < w.size(); i++)\n"
      "      $write(\" %0d %0d\", w[i][0], w[i][1]);\n"
      "    $display(\"\");\n"
      "  endtask\n"
      "  task show_fixed();\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", f[0][0], f[0][1], f[1][0],\n"
      "             f[1][1], f[2][0], f[2][1]);\n"
      "  endtask\n"
      "  initial begin\n"
      "    w = {mat_t'(bits), r};\n"
      "    show();\n"
      "    w = {r, rows_t'(bits)};\n"
      "    show();\n"
      "    f = {mat_t'(bits), r};\n"
      "    show_fixed();\n"
      "    f = {r, rows_t'(bits)};\n"
      "    show_fixed();\n"
      "  end\n"
      "endmodule\n",
      "3: 1 2 3 4 5 6\n"
      "3: 5 6 1 2 3 4\n"
      "1 2 3 4 5 6\n"
      "5 6 1 2 3 4\n");
}

TEST(TypedConcatItemSim, ACastOfAnArrayOfStringsGivesEachString) {
  ExpectPrinted(
      "module t;\n"
      "  typedef string names_t [2];\n"
      "  string a [2] = '{\"ab\", \"longer than eight\"};\n"
      "  string q [$];\n"
      "  string f [3];\n"
      "  initial begin\n"
      "    q = {names_t'(a), \"d\"};\n"
      "    $display(\"%0d %s %s %s\", q.size(), q[0], q[1], q[2]);\n"
      "    f = {\"d\", names_t'(a)};\n"
      "    $display(\"%s %s %s\", f[0], f[1], f[2]);\n"
      "  end\n"
      "endmodule\n",
      "3 ab longer than eight d\n"
      "d ab longer than eight\n");
}

TEST(TypedConcatItemSim, APatternWithKeysGivesEachElementOfItsType) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  typedef int down_t [1:0];\n"
      "  int q [$];\n"
      "  int d [];\n"
      "  int f [3];\n"
      "  initial begin\n"
      "    q = {row_t'{1: 8, 0: 7}, 5};\n"
      "    $display(\"%p\", q);\n"
      "    q = {down_t'{0: 8, 1: 7}, 5};\n"
      "    $display(\"%p\", q);\n"
      "    d = {5, row_t'{int: 9}};\n"
      "    $display(\"%p\", d);\n"
      "    f = {row_t'{default: 4}, 5};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "    f = {5, row_t'{1: 8, default: 7}};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "  end\n"
      "endmodule\n",
      "'{7, 8, 5}\n"
      "'{7, 8, 5}\n"
      "'{5, 9, 9}\n"
      "4 4 5\n"
      "5 7 8\n");
}

TEST(TypedConcatItemSim, APatternOfAnArrayOfRowsGivesEachRow) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int mat_t [2][2];\n"
      "  typedef int lists_t [2][$];\n"
      "  int r [2] = '{5, 6};\n"
      "  int w [$][2];\n"
      "  int g [$][$];\n"
      "  int f [3][2];\n"
      "  initial begin\n"
      "    w = {mat_t'{default: 7}, r};\n"
      "    $display(\"%0d: %0d %0d %0d %0d %0d %0d\", w.size(), w[0][0], "
      "w[0][1],\n"
      "             w[1][0], w[1][1], w[2][0], w[2][1]);\n"
      "    w = {r, mat_t'{'{1, 2}, '{3, 4}}};\n"
      "    $display(\"%0d: %0d %0d %0d %0d %0d %0d\", w.size(), w[0][0], "
      "w[0][1],\n"
      "             w[1][0], w[1][1], w[2][0], w[2][1]);\n"
      "    g = {lists_t'{'{1, 2, 3}, '{4}}, r};\n"
      "    $display(\"%p\", g);\n"
      "    f = {r, mat_t'{'{1, 2}, '{3, 4}}};\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", f[0][0], f[0][1], f[1][0],\n"
      "             f[1][1], f[2][0], f[2][1]);\n"
      "  end\n"
      "endmodule\n",
      "3: 7 7 7 7 5 6\n"
      "3: 5 6 1 2 3 4\n"
      "'{'{1, 2, 3}, '{4}, '{5, 6}}\n"
      "5 6 1 2 3 4\n");
}

TEST(TypedConcatItemSim, AnItemOfATypedPatternIsHeldInTheElementType) {
  ExpectPrinted(
      "module t;\n"
      "  typedef byte bytes_t [2];\n"
      "  int q [$];\n"
      "  int f [3];\n"
      "  initial begin\n"
      "    q = {bytes_t'{300, 200}, 5};\n"
      "    $display(\"%p\", q);\n"
      "    f = {5, bytes_t'{300, 200}};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "  end\n"
      "endmodule\n",
      "'{44, -56, 5}\n"
      "5 44 -56\n");
}

TEST(TypedConcatItemSim, ATypedPatternOfHandlesOrStructuresGivesEachElement) {
  ExpectPrinted(
      "module t;\n"
      "  class C;\n"
      "    int x;\n"
      "    function new(int v);\n"
      "      x = v;\n"
      "    endfunction\n"
      "  endclass\n"
      "  typedef C pair_t [2];\n"
      "  typedef struct { int a; byte b; } s_t;\n"
      "  typedef s_t structs_t [2];\n"
      "  C one = new(1);\n"
      "  C two = new(2);\n"
      "  C hq [$];\n"
      "  C hf [3];\n"
      "  s_t s;\n"
      "  s_t sq [$];\n"
      "  initial begin\n"
      "    hq = {pair_t'{one, two}, one};\n"
      "    $display(\"%0d %0d %0d %0d\", hq.size(), hq[0].x, hq[1].x, "
      "hq[2].x);\n"
      "    hf = {pair_t'{default: two}, one};\n"
      "    $display(\"%0d %0d %0d\", hf[0].x, hf[1].x, hf[2].x);\n"
      "    hf = {one, pair_t'{two, one}};\n"
      "    $display(\"%0d %0d %0d\", hf[0].x, hf[1].x, hf[2].x);\n"
      "    s.a = 7;\n"
      "    s.b = 8;\n"
      "    sq = {structs_t'{'{3, 4}, '{5, 6}}, s};\n"
      "    $display(\"%0d %0d %0d %0d\", sq.size(), sq[0].a, sq[1].b, "
      "sq[2].a);\n"
      "  end\n"
      "endmodule\n",
      "3 1 2 1\n"
      "2 2 1\n"
      "1 2 1\n"
      "3 3 6 7\n");
}

TEST(TypedConcatItemSim, ACastToATypeThatIsNoArrayIsASingleElement) {
  ExpectPrinted(
      "module t;\n"
      "  int q [$];\n"
      "  bit c = 1;\n"
      "  initial begin\n"
      "    q = {byte'(300), 3};\n"
      "    $display(\"%p\", q);\n"
      "    q = {c ? byte'(300) : 2, 3};\n"
      "    $display(\"%p\", q);\n"
      "  end\n"
      "endmodule\n",
      "'{44, 3}\n"
      "'{44, 3}\n");
}

TEST(TypedConcatItemSim, ATypedOperandOfAConditionalItemGivesEachElement) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  logic [63:0] bits = {32'd7, 32'd8};\n"
      "  int q [$];\n"
      "  int f [3];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    q = {c ? row_t'(bits) : row_t'{default: 1}, 5};\n"
      "    $display(\"%p\", q);\n"
      "    c = 1;\n"
      "    q = {c ? row_t'(bits) : row_t'{default: 1}, 5};\n"
      "    $display(\"%p\", q);\n"
      "    f = {5, c ? row_t'(bits) : row_t'{default: 1}};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "  end\n"
      "endmodule\n",
      "'{1, 1, 5}\n"
      "'{7, 8, 5}\n"
      "5 7 8\n");
}

TEST(TypedConcatItemSim, ATypedItemInARowOfAQueueOfQueuesGivesEachElement) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  logic [63:0] bits = {32'd7, 32'd8};\n"
      "  int g [$][$];\n"
      "  initial begin\n"
      "    g = '{ {row_t'(bits), 5}, {6} };\n"
      "    $display(\"%p\", g);\n"
      "    g = '{ {4}, row_t'{1: 8, 0: 7} };\n"
      "    $display(\"%p\", g);\n"
      "  end\n"
      "endmodule\n",
      "'{'{7, 8, 5}, '{6}}\n"
      "'{'{4}, '{7, 8}}\n");
}

TEST(TypedConcatItemSim, ACastIsARowOfAnAssignmentPattern) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  logic [63:0] bits = {32'd7, 32'd8};\n"
      "  int r [2] = '{5, 6};\n"
      "  int a [2][2];\n"
      "  int i [2][2] = '{row_t'(64'h00000001_00000002), '{3, 4}};\n"
      "  initial begin\n"
      "    a = '{row_t'(bits), r};\n"
      "    $display(\"%0d %0d %0d %0d\", a[0][0], a[0][1], a[1][0], a[1][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", i[0][0], i[0][1], i[1][0], i[1][1]);\n"
      "  end\n"
      "endmodule\n",
      "7 8 5 6\n"
      "1 2 3 4\n");
}

TEST(TypedConcatItemSim, TheTypeOfAnItemIsFoundInAPackageAndInABlock) {
  ExpectPrinted(
      "package p;\n"
      "  typedef int row_t [2];\n"
      "endpackage\n"
      "module t;\n"
      "  logic [63:0] bits = {32'd7, 32'd8};\n"
      "  int q [$];\n"
      "  initial begin\n"
      "    typedef int local_t [2];\n"
      "    q = {p::row_t'(bits), 5};\n"
      "    $display(\"%p\", q);\n"
      "    q = {local_t'(bits), p::row_t'{default: 3}};\n"
      "    $display(\"%p\", q);\n"
      "  end\n"
      "endmodule\n",
      "'{7, 8, 5}\n"
      "'{7, 8, 3, 3}\n");
}

TEST(TypedConcatItemSim, ACallInACastItemRunsOnce) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  int calls;\n"
      "  int q [$];\n"
      "  int f [3];\n"
      "  function logic [63:0] made();\n"
      "    calls++;\n"
      "    return {32'd7, 32'd8};\n"
      "  endfunction\n"
      "  initial begin\n"
      "    q = {row_t'(made()), 5};\n"
      "    $display(\"%p %0d\", q, calls);\n"
      "    f = {5, row_t'(made())};\n"
      "    $display(\"%0d %0d %0d %0d\", f[0], f[1], f[2], calls);\n"
      "  end\n"
      "endmodule\n",
      "'{7, 8, 5} 1\n"
      "5 7 8 2\n");
}

TEST(TypedConcatItemSim, ACastWhoseSourceHasAnotherSizeIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  byte bytes [$] = '{1, 2, 3};\n"
      "  int q [$];\n"
      "  int f [3];\n"
      "  initial begin\n"
      "    q = {row_t'(bytes), 5};\n"
      "    f = {5, row_t'(bytes)};\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {7u, 8u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "the source streams 24 bits, where the type holds 64", line, "6.24.3"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(TypedConcatItemSim, RowsOfAnotherSizeThanTheTargetsAreReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef int mat_t [2][3];\n"
      "  int m [2][3];\n"
      "  int w [$][2];\n"
      "  initial begin\n"
      "    w = {m};\n"
      "    w = {mat_t'{default: 7}};\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {6u, 7u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "array size mismatch in assignment to fixed-size array", line, "7.6"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

}  // namespace
