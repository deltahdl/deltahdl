#include <gtest/gtest.h>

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

TEST(AssocConcatItemSim, AnItemGivesEachEntryInIndexOrder) {
  ExpectPrinted(
      "module t;\n"
      "  int by_name [string];\n"
      "  int by_number [int];\n"
      "  int none [int];\n"
      "  int q [$];\n"
      "  int d [];\n"
      "  int f [3];\n"
      "  initial begin\n"
      "    by_name[\"b\"] = 20;\n"
      "    by_name[\"a\"] = 10;\n"
      "    by_number[7] = 3;\n"
      "    by_number[-2] = 1;\n"
      "    by_number[4] = 2;\n"
      "    q = {by_name, 5};\n"
      "    $display(\"%p\", q);\n"
      "    q = {5, by_number};\n"
      "    $display(\"%p\", q);\n"
      "    q = {none, 6};\n"
      "    $display(\"%p\", q);\n"
      "    q = {none};\n"
      "    $display(\"%0d\", q.size());\n"
      "    d = {by_name, by_number};\n"
      "    $display(\"%p\", d);\n"
      "    f = {9, by_name};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "  end\n"
      "endmodule\n",
      "'{10, 20, 5}\n"
      "'{5, 1, 2, 3}\n"
      "'{6}\n"
      "0\n"
      "'{10, 20, 1, 2, 3}\n"
      "9 10 20\n");
}

TEST(AssocConcatItemSim, AnItemMayBeDeclaredInAnyScope) {
  ExpectPrinted(
      "package p;\n"
      "  int m [string];\n"
      "endpackage\n"
      "class C;\n"
      "  int m [int];\n"
      "  static int s [string];\n"
      "  function void show();\n"
      "    int q [$];\n"
      "    s[\"k\"] = 7;\n"
      "    q = {m, 5};\n"
      "    $display(\"%p\", q);\n"
      "    q = {this.m, s};\n"
      "    $display(\"%p\", q);\n"
      "  endfunction\n"
      "endclass\n"
      "module leaf;\n"
      "  int m [int];\n"
      "  initial begin\n"
      "    m[2] = 22;\n"
      "    m[1] = 21;\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  typedef struct { int m [string]; int k; } s_t;\n"
      "  s_t s;\n"
      "  C o = new;\n"
      "  int q [$];\n"
      "  leaf u();\n"
      "  initial begin\n"
      "    #1;\n"
      "    begin\n"
      "      int m [string];\n"
      "      m[\"y\"] = 2;\n"
      "      m[\"x\"] = 1;\n"
      "      q = {m, 5};\n"
      "      $display(\"%p\", q);\n"
      "    end\n"
      "    o.m[3] = 30;\n"
      "    o.m[1] = 10;\n"
      "    o.show();\n"
      "    q = {o.m, 6};\n"
      "    $display(\"%p\", q);\n"
      "    q = {C::s, 6};\n"
      "    $display(\"%p\", q);\n"
      "    p::m[\"n\"] = 8;\n"
      "    p::m[\"m\"] = 4;\n"
      "    q = {p::m, 6};\n"
      "    $display(\"%p\", q);\n"
      "    s.m[\"d\"] = 12;\n"
      "    s.m[\"c\"] = 11;\n"
      "    q = {s.m, 6};\n"
      "    $display(\"%p\", q);\n"
      "    q = {u.m, 6};\n"
      "    $display(\"%p\", q);\n"
      "  end\n"
      "endmodule\n",
      "'{1, 2, 5}\n"
      "'{10, 30, 5}\n"
      "'{10, 30, 7}\n"
      "'{10, 30, 6}\n"
      "'{7, 6}\n"
      "'{4, 8, 6}\n"
      "'{11, 12, 6}\n"
      "'{21, 22, 6}\n");
}

TEST(AssocConcatItemSim, AnItemOfAParameterizedClassIsReachedThroughAHandle) {
  ExpectPrinted(
      "class C #(type T = int);\n"
      "  T m [string];\n"
      "  T l [$];\n"
      "endclass\n"
      "module t;\n"
      "  C #(byte) a = new;\n"
      "  C #(byte) b = new;\n"
      "  int q [$];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    a.m[\"b\"] = 2;\n"
      "    a.m[\"a\"] = 1;\n"
      "    a.l = '{3, 4};\n"
      "    b.l = '{6};\n"
      "    q = {a.m, 5};\n"
      "    $display(\"%p\", q);\n"
      "    q = {c ? a.l : b.l, 5};\n"
      "    $display(\"%p\", q);\n"
      "    c = 1;\n"
      "    q = {c ? a.l : b.l, 5};\n"
      "    $display(\"%p\", q);\n"
      "  end\n"
      "endmodule\n",
      "'{1, 2, 5}\n"
      "'{6, 5}\n"
      "'{3, 4, 5}\n");
}

TEST(AssocConcatItemSim, EntriesMayBeStringsRealsOrHandles) {
  ExpectPrinted(
      "class C;\n"
      "  int v;\n"
      "  function new(int first);\n"
      "    v = first;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  string names [int];\n"
      "  real sizes [string];\n"
      "  C objects [int];\n"
      "  string s [$];\n"
      "  real r [$];\n"
      "  C h [$];\n"
      "  initial begin\n"
      "    names[2] = \"two\";\n"
      "    names[1] = \"one\";\n"
      "    s = {names, \"end\"};\n"
      "    $display(\"%0d [%s] [%s] [%s]\", s.size(), s[0], s[1], s[2]);\n"
      "    sizes[\"b\"] = 2.5;\n"
      "    sizes[\"a\"] = 1.5;\n"
      "    r = {sizes, 3.5};\n"
      "    $display(\"%0d %.1f %.1f %.1f\", r.size(), r[0], r[1], r[2]);\n"
      "    objects[5] = new(50);\n"
      "    objects[4] = new(40);\n"
      "    h = {objects, null};\n"
      "    $display(\"%0d %0d %0d %0d\", h.size(), h[0].v, h[1].v, h[2] == "
      "null);\n"
      "  end\n"
      "endmodule\n",
      "3 [one] [two] [end]\n"
      "3 1.5 2.5 3.5\n"
      "3 40 50 1\n");
}

TEST(AssocConcatItemSim, AConditionalItemGivesTheEntriesOfTheChosenArray) {
  ExpectPrinted(
      "module t;\n"
      "  int a [string];\n"
      "  int same [string];\n"
      "  int other_key [string];\n"
      "  int other_value [string];\n"
      "  int ia [int];\n"
      "  int isame [int];\n"
      "  int iother_key [int];\n"
      "  int iother_value [int];\n"
      "  int q [$];\n"
      "  bit c;\n"
      "  logic x = 1'bx;\n"
      "  initial begin\n"
      "    a[\"a\"] = 1;\n"
      "    a[\"b\"] = 2;\n"
      "    same[\"b\"] = 2;\n"
      "    same[\"a\"] = 1;\n"
      "    other_key[\"a\"] = 1;\n"
      "    other_key[\"c\"] = 2;\n"
      "    other_value[\"a\"] = 1;\n"
      "    other_value[\"b\"] = 9;\n"
      "    ia[1] = 3;\n"
      "    ia[2] = 4;\n"
      "    isame[2] = 4;\n"
      "    isame[1] = 3;\n"
      "    iother_key[1] = 3;\n"
      "    iother_key[5] = 4;\n"
      "    iother_value[1] = 3;\n"
      "    iother_value[2] = 8;\n"
      "    q = {c ? a : other_value, 5};\n"
      "    $display(\"%p\", q);\n"
      "    c = 1;\n"
      "    q = {c ? a : other_value, 5};\n"
      "    $display(\"%p\", q);\n"
      "    q = {x ? a : same, x ? ia : isame};\n"
      "    $display(\"%p\", q);\n"
      "    q = {x ? a : other_key, 5};\n"
      "    $display(\"%p\", q);\n"
      "    q = {x ? a : other_value, 6};\n"
      "    $display(\"%p\", q);\n"
      "    q = {x ? ia : iother_key, 7};\n"
      "    $display(\"%p\", q);\n"
      "    q = {x ? ia : iother_value, 8};\n"
      "    $display(\"%p\", q);\n"
      "  end\n"
      "endmodule\n",
      "'{1, 9, 5}\n"
      "'{1, 2, 5}\n"
      "'{1, 2, 3, 4}\n"
      "'{5}\n"
      "'{6}\n"
      "'{7}\n"
      "'{8}\n");
}

TEST(AssocConcatItemSim, AnArrayOfArraysGivesARowForEachEntry) {
  ExpectPrinted(
      "module t;\n"
      "  int a [string][2];\n"
      "  int b [string][2];\n"
      "  int v [int][$];\n"
      "  int none [int][$];\n"
      "  int row [2] = '{5, 6};\n"
      "  int w [$][2];\n"
      "  int f [3][2];\n"
      "  int r [$][$];\n"
      "  bit c = 1;\n"
      "  logic x = 1'bx;\n"
      "  task show();\n"
      "    $write(\"%0d:\", w.size());\n"
      "    for (int i = 0; i < w.size(); i++)\n"
      "      $write(\" %0d %0d\", w[i][0], w[i][1]);\n"
      "    $display(\"\");\n"
      "  endtask\n"
      "  initial begin\n"
      "    a[\"b\"] = '{3, 4};\n"
      "    a[\"a\"] = '{1, 2};\n"
      "    b[\"a\"] = '{1, 2};\n"
      "    b[\"b\"] = '{3, 7};\n"
      "    v[9] = '{7};\n"
      "    v[2] = '{8, 9};\n"
      "    v[4] = '{1};\n"
      "    v.delete(4);\n"
      "    w = {a, row};\n"
      "    show();\n"
      "    w = {c ? a : b};\n"
      "    show();\n"
      "    w = {x ? a : b, row};\n"
      "    show();\n"
      "    b[\"b\"] = '{3, 4};\n"
      "    w = {row, x ? a : b};\n"
      "    show();\n"
      "    r = {none, v};\n"
      "    $display(\"%p\", r);\n"
      "    f = {row, a};\n"
      "    $write(\"%0d %0d \", f[0][0], f[0][1]);\n"
      "    $write(\"%0d %0d \", f[1][0], f[1][1]);\n"
      "    $display(\"%0d %0d\", f[2][0], f[2][1]);\n"
      "  end\n"
      "endmodule\n",
      "3: 1 2 3 4 5 6\n"
      "2: 1 2 3 4\n"
      "1: 5 6\n"
      "3: 5 6 1 2 3 4\n"
      "'{'{8, 9}, '{7}}\n"
      "5 6 1 2 3 4\n");
}

TEST(AssocConcatItemSim, AnItemOfARowGivesEachEntryToTheRow) {
  ExpectPrinted(
      "module t;\n"
      "  int m [string];\n"
      "  int r [$][$];\n"
      "  initial begin\n"
      "    m[\"b\"] = 2;\n"
      "    m[\"a\"] = 1;\n"
      "    r = '{ {m, 5}, {7} };\n"
      "    $display(\"%p\", r);\n"
      "  end\n"
      "endmodule\n",
      "'{'{1, 2, 5}, '{7}}\n");
}

TEST(AssocConcatItemSim, ATypedPatternItemGivesItsEntriesInIndexOrder) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int m_t [string];\n"
      "  m_t m;\n"
      "  int q [$];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    m[\"k\"] = 4;\n"
      "    q = {m_t'{\"b\": 2, \"a\": 1}, 5};\n"
      "    $display(\"%p\", q);\n"
      "    q = {c ? m : m_t'{\"z\": 9}, 5};\n"
      "    $display(\"%p\", q);\n"
      "  end\n"
      "endmodule\n",
      "'{1, 2, 5}\n"
      "'{9, 5}\n");
}

TEST(AssocConcatItemSim, WhatMapGivesIsAnItemOfEveryEntry) {
  ExpectPrinted(
      "module t;\n"
      "  int aa [string] = '{\"b\": 2, \"a\": 1};\n"
      "  int ab [string] = '{\"a\": 3};\n"
      "  int ai [int] = '{9: 4, 2: 3};\n"
      "  int q [$];\n"
      "  int f [3];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    q = {aa.map() with (item * 10), 5};\n"
      "    $display(\"%p\", q);\n"
      "    f = {5, ai.map(e) with (byte'(-e))};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "    repeat (2) begin\n"
      "      c = !c;\n"
      "      q = {c ? aa.map with (item + 1) : ab, 5};\n"
      "      $display(\"%p\", q);\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      "'{10, 20, 5}\n"
      "5 -3 -4\n"
      "'{2, 3, 5}\n"
      "'{3, 5}\n");
}

TEST(AssocConcatItemSim, AnItemReachedThroughANullHandleIsReported) {
  SimFixture f;
  RunCapture(
      "typedef int m_t [int];\n"
      "class C;\n"
      "  m_t m;\n"
      "  function m_t held();\n"
      "    return m;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C o;\n"
      "  C a [1];\n"
      "  int q [$];\n"
      "  initial begin\n"
      "    q = {o.m, 5};\n"
      "    q = {a[0].held(), 6};\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "property 'm' read through a null handle", 13,
                            "8.4"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "method 'held' called", 14, "8.4"));
}

TEST(AssocConcatItemSim, AConditionalOperandOfAnotherTypeIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  int m [string];\n"
      "  int q [$];\n"
      "  bit c;\n"
      "  initial q = {c ? m : int'(3), 5};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the operands of a conditional operator shall be "
                            "of equivalent types",
                            5, "11.4.11"));
}

TEST(AssocConcatItemSim, AnElementReachedThroughANullHandleIsReported) {
  SimFixture f;
  RunCapture(
      "class C;\n"
      "  int m [string][int];\n"
      "endclass\n"
      "module t;\n"
      "  C o;\n"
      "  int q [$];\n"
      "  initial q = {o.m[\"k\"], 5};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "property 'm' read through a null handle", 7,
                            "8.4"));
}

}  // namespace
