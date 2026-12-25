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

TEST(ArrayConcatItemSim, AConditionalItemGivesEachElementOfTheChosenArray) {
  ExpectPrinted(
      "module t;\n"
      "  int a [$] = '{1, 2, 3};\n"
      "  int b [$] = '{4};\n"
      "  int q [$];\n"
      "  int d [];\n"
      "  int f [4];\n"
      "  int g [2];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    repeat (2) begin\n"
      "      c = !c;\n"
      "      q = {c ? a : b, 5};\n"
      "      $write(\"%p \", q);\n"
      "      q = {5, c ? a : b};\n"
      "      $write(\"%p \", q);\n"
      "      q = {c ? a : b};\n"
      "      $write(\"%p \", q);\n"
      "      d = {5, c ? a : b, 6};\n"
      "      $display(\"%p\", d);\n"
      "    end\n"
      "    g = {c ? a : b, 5};\n"
      "    c = 1;\n"
      "    f = {c ? a : b, 5};\n"
      "    $display(\"%0d %0d\", g[0], g[1]);\n"
      "    $display(\"%0d %0d %0d %0d\", f[0], f[1], f[2], f[3]);\n"
      "  end\n"
      "endmodule\n",
      "'{1, 2, 3, 5} '{5, 1, 2, 3} '{1, 2, 3} '{5, 1, 2, 3, 6}\n"
      "'{4, 5} '{5, 4} '{4} '{5, 4, 6}\n"
      "4 5\n"
      "1 2 3 5\n");
}

TEST(ArrayConcatItemSim, AConditionalOverSingleValuesIsOneElement) {
  ExpectPrinted(
      "module t;\n"
      "  int a [$] = '{1, 2, 3};\n"
      "  int b [$] = '{4};\n"
      "  int q [$];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    repeat (2) begin\n"
      "      c = !c;\n"
      "      q = {c ? 1 : 2, 5};\n"
      "      $write(\"%p \", q);\n"
      "      q = {c ? a[1] : b[0], 5};\n"
      "      $display(\"%p\", q);\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      "'{1, 5} '{2, 5}\n"
      "'{2, 5} '{4, 5}\n");
}

TEST(ArrayConcatItemSim, AConditionalItemInAMethodChoosesAmongProperties) {
  ExpectPrinted(
      "module t;\n"
      "  class C;\n"
      "    int p [$] = '{1, 2};\n"
      "    int r [$] = '{3};\n"
      "    int g [2] = '{4, 5};\n"
      "    int h [2] = '{6, 7};\n"
      "    function void m(bit c);\n"
      "      int n = 9;\n"
      "      int q [$];\n"
      "      int f [3];\n"
      "      q = {c ? p : this.r, n};\n"
      "      f = {n, c ? this.g : h};\n"
      "      $display(\"%p %0d %0d %0d\", q, f[0], f[1], f[2]);\n"
      "    endfunction\n"
      "  endclass\n"
      "  C o = new;\n"
      "  int q [$];\n"
      "  initial begin\n"
      "    o.m(1);\n"
      "    o.m(0);\n"
      "    q = {1'b1 ? o.p : o.r, 9};\n"
      "    $write(\"%p \", q);\n"
      "    q = {1'b0 ? o.p : o.r, 9};\n"
      "    $display(\"%p\", q);\n"
      "  end\n"
      "endmodule\n",
      "'{1, 2, 9} 9 4 5\n"
      "'{3, 9} 9 6 7\n"
      "'{1, 2, 9} '{3, 9}\n");
}

TEST(ArrayConcatItemSim, AConditionalItemChoosesSlicesCallsAndPatterns) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int iq_t [$];\n"
      "  int calls;\n"
      "  function automatic iq_t mk(int n);\n"
      "    calls++;\n"
      "    return '{n, n + 1};\n"
      "  endfunction\n"
      "  int a [$] = '{10, 11, 12, 13};\n"
      "  int w [4] = '{20, 21, 22, 23};\n"
      "  int q [$];\n"
      "  int f [3];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    repeat (2) begin\n"
      "      c = !c;\n"
      "      q = {c ? a[1:2] : a, 9};\n"
      "      $write(\"%p \", q);\n"
      "      q = {9, c ? mk(20) : iq_t'{30, 31, 32}};\n"
      "      $write(\"%p %0d \", q, calls);\n"
      "      f = {c ? w[0:1] : w[2:3], 9};\n"
      "      $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      "'{11, 12, 9} '{9, 20, 21} 1 20 21 9\n"
      "'{10, 11, 12, 13, 9} '{9, 30, 31, 32} 1 22 23 9\n");
}

TEST(ArrayConcatItemSim, AConditionalItemChoosesWhatAnArrayMethodGives) {
  ExpectPrinted(
      "module t;\n"
      "  int a [$] = '{1, 2, 3};\n"
      "  int b [$] = '{7};\n"
      "  int rows [$][2] = '{'{20, 21}, '{22, 23}};\n"
      "  int r [2] = '{30, 31};\n"
      "  int q [$];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    repeat (2) begin\n"
      "      c = !c;\n"
      "      q = {c ? a.find with (item > 1) : b, 9};\n"
      "      $write(\"%p \", q);\n"
      "      q = {c ? a.find_last with (item > 1) : b, 9};\n"
      "      $write(\"%p \", q);\n"
      "      q = {c ? a.find_first_index with (item > 1) : b, 9};\n"
      "      $write(\"%p \", q);\n"
      "      q = {c ? a.find_index with (item > 1) : b, 9};\n"
      "      $write(\"%p \", q);\n"
      "      q = {c ? a.map() with (item * 10) : b, 9};\n"
      "      $write(\"%p \", q);\n"
      "      q = {c ? rows.pop_front() : r, 9};\n"
      "      $display(\"%p %0d\", q, rows.size());\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      "'{2, 3, 9} '{3, 9} '{1, 9} '{1, 2, 9} '{10, 20, 30, 9} '{20, 21, 9} 1\n"
      "'{7, 9} '{7, 9} '{7, 9} '{7, 9} '{7, 9} '{30, 31, 9} 1\n");
}

TEST(ArrayConcatItemSim, AnUnknownConditionMergesIntegralElements) {
  ExpectPrinted(
      "module t;\n"
      "  logic x = 1'bx;\n"
      "  int a [$] = '{1, 2, 3};\n"
      "  int b [$] = '{1, 9, 3};\n"
      "  int s [$] = '{4};\n"
      "  logic [7:0] va [2] = '{8'h11, 8'h22};\n"
      "  logic [7:0] vb [2] = '{8'h11, 8'h23};\n"
      "  int q [$];\n"
      "  logic [31:0] l [$];\n"
      "  logic [7:0] v [$];\n"
      "  initial begin\n"
      "    q = {x ? a : b, 5};\n"
      "    $write(\"%p \", q);\n"
      "    l = {x ? a : b, 5};\n"
      "    $write(\"%0d %0d \", l.size(), l[1]);\n"
      "    q = {x ? a : s, 5};\n"
      "    $display(\"%p\", q);\n"
      "    v = {x ? va : vb, 8'h33};\n"
      "    $display(\"%0d %h %h %h\", v.size(), v[0], v[1], v[2]);\n"
      "  end\n"
      "endmodule\n",
      "'{1, 0, 3, 5} 4 0 '{5}\n"
      "3 11 xx 33\n");
}

TEST(ArrayConcatItemSim, AnUnknownConditionMergesElementsOfOtherTypes) {
  ExpectPrinted(
      "module t;\n"
      "  typedef struct { int n; logic [3:0] l; } s_t;\n"
      "  class C;\n"
      "    int id;\n"
      "  endclass\n"
      "  logic x = 1'bx;\n"
      "  string sa [2] = '{\"one\", \"two\"};\n"
      "  string sb [2] = '{\"one\", \"too\"};\n"
      "  string s [$];\n"
      "  real ra [2] = '{1.5, 2.5};\n"
      "  real rb [2] = '{1.5, 3.5};\n"
      "  real r [$];\n"
      "  C k1 = new;\n"
      "  C k2 = new;\n"
      "  C ka [2];\n"
      "  C kb [2];\n"
      "  C k [$];\n"
      "  s_t ta [2];\n"
      "  s_t tb [2];\n"
      "  s_t u [$];\n"
      "  initial begin\n"
      "    s = {x ? sa : sb, \"z\"};\n"
      "    $display(\"%0d [%s] [%s] [%s]\", s.size(), s[0], s[1], s[2]);\n"
      "    r = {x ? ra : rb, 5.5};\n"
      "    $display(\"%0d %.1f %.1f %.1f\", r.size(), r[0], r[1], r[2]);\n"
      "    ka[0] = k1; ka[1] = k1;\n"
      "    kb[0] = k1; kb[1] = k2;\n"
      "    k = {x ? ka : kb};\n"
      "    $display(\"%0d %0d %0d\", k.size(), k[0] == k1, k[1] == null);\n"
      "    ta[0] = '{1, 4'h2}; ta[1] = '{3, 4'h4};\n"
      "    tb[0] = '{1, 4'h2}; tb[1] = '{3, 4'h5};\n"
      "    u = {x ? ta : tb};\n"
      "    $display(\"%0d %0d %h %0d %h\", u.size(), u[0].n, u[0].l, u[1].n,\n"
      "             u[1].l);\n"
      "  end\n"
      "endmodule\n",
      "3 [one] [] [z]\n"
      "3 1.5 0.0 5.5\n"
      "2 1 1\n"
      "2 1 2 0 x\n");
}

TEST(ArrayConcatItemSim, AnUnknownConditionMergesPackedStructures) {
  ExpectPrinted(
      "module t;\n"
      "  typedef struct packed { logic [3:0] a; logic [3:0] b; } four_t;\n"
      "  typedef struct packed { bit [3:0] a; bit [3:0] b; } two_t;\n"
      "  logic x = 1'bx;\n"
      "  four_t fa [2] = '{8'h12, 8'h34};\n"
      "  four_t fb [2] = '{8'h12, 8'h35};\n"
      "  two_t ta [2] = '{8'h12, 8'h34};\n"
      "  two_t tb [2] = '{8'h12, 8'h35};\n"
      "  logic [7:0] v [$];\n"
      "  initial begin\n"
      "    v = {x ? fa : fb};\n"
      "    $write(\"%h %h|\", v[0], v[1]);\n"
      "    v = {x ? ta : tb};\n"
      "    $display(\"%h %h\", v[0], v[1]);\n"
      "  end\n"
      "endmodule\n",
      "12 xx|12 00\n");
}

TEST(ArrayConcatItemSim, AnUnknownConditionMergesWhatMapGives) {
  ExpectPrinted(
      "module t;\n"
      "  typedef struct { int n; logic [3:0] l; } s_t;\n"
      "  class C;\n"
      "    int id;\n"
      "    function new(int v);\n"
      "      id = v;\n"
      "    endfunction\n"
      "  endclass\n"
      "  logic x = 1'bx;\n"
      "  integer a [$] = '{1, 2, 3};\n"
      "  integer b [$] = '{1, 9, 3};\n"
      "  int c [$] = '{0, 1, 7};\n"
      "  string sa [2] = '{\"a\", \"b\"};\n"
      "  string sb [2] = '{\"a\", \"c\"};\n"
      "  int m1 [2][2] = '{'{1, 2}, '{3, 4}};\n"
      "  int m2 [2][2] = '{'{1, 5}, '{6, 4}};\n"
      "  s_t ta [2];\n"
      "  s_t tb [2];\n"
      "  C one = new(1);\n"
      "  C two = new(2);\n"
      "  C ka [2];\n"
      "  C kb [2];\n"
      "  logic [31:0] l [$];\n"
      "  string s [$];\n"
      "  initial begin\n"
      "    l = {x ? a.map() with (item) : b.map() with (item)};\n"
      "    $write(\"%0d %0d %0d|\", l[0], l[1], l[2]);\n"
      "    l = {x ? a.map() with (int'(item)) : b.map() with (int'(item))};\n"
      "    $write(\"%0d %0d %0d|\", l[0], l[1], l[2]);\n"
      "    l = {x ? a.map with (item.index) : c};\n"
      "    $display(\"%0d %0d %0d\", l[0], l[1], l[2]);\n"
      "    l = {x ? m1.map(row) with (row[0]) : m2.map(row) with (row[0])};\n"
      "    $write(\"%0d %0d|\", l[0], l[1]);\n"
      "    ta[0] = '{1, 4'h2}; ta[1] = '{3, 4'h4};\n"
      "    tb[0] = '{1, 4'h2}; tb[1] = '{5, 4'h4};\n"
      "    l = {x ? ta.map() with (item.n) : tb.map() with (item.n)};\n"
      "    $write(\"%0d %0d|\", l[0], l[1]);\n"
      "    ka[0] = one; ka[1] = two;\n"
      "    kb[0] = one; kb[1] = one;\n"
      "    l = {x ? ka.map() with (item.id) : kb.map() with (item.id)};\n"
      "    $write(\"%0d %0d|\", l[0], l[1]);\n"
      "    s = {x ? sa.map() with (item) : sb.map() with (item)};\n"
      "    $display(\"[%s] [%s]\", s[0], s[1]);\n"
      "  end\n"
      "endmodule\n",
      "1 x 3|1 0 3|0 1 0\n"
      "1 0|1 0|1 0|[a] []\n");
}

TEST(ArrayConcatItemSim, AnUnknownConditionMergesWholeRows) {
  ExpectPrinted(
      "module t;\n"
      "  logic x = 1'bx;\n"
      "  int m1 [2][2] = '{'{1, 2}, '{3, 4}};\n"
      "  int m2 [2][2] = '{'{1, 2}, '{3, 5}};\n"
      "  int m3 [2][2] = '{'{9, 2}, '{3, 4}};\n"
      "  int r [2] = '{5, 6};\n"
      "  int w [$][2];\n"
      "  int f [3][2];\n"
      "  initial begin\n"
      "    w = {x ? m1 : m2};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", w.size(), w[0][0], w[0][1],\n"
      "             w[1][0], w[1][1]);\n"
      "    w = {x ? m1 : m3};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", w.size(), w[0][0], w[0][1],\n"
      "             w[1][0], w[1][1]);\n"
      "    f = {x ? m1 : m2, r};\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", f[0][0], f[0][1], f[1][0],\n"
      "             f[1][1], f[2][0], f[2][1]);\n"
      "    f = {x ? m1 : m3, r};\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", f[0][0], f[0][1], f[1][0],\n"
      "             f[1][1], f[2][0], f[2][1]);\n"
      "  end\n"
      "endmodule\n",
      "2 1 2 0 0\n"
      "2 0 0 3 4\n"
      "1 2 0 0 5 6\n"
      "0 0 3 4 5 6\n");
}

TEST(ArrayConcatItemSim, AConditionalItemGivesTheRowsOfTheChosenArray) {
  ExpectPrinted(
      "module t;\n"
      "  int qa [$][$] = '{'{1, 2}, '{3}};\n"
      "  int qb [$][$] = '{'{4}};\n"
      "  int qc [$][$] = '{'{7}, '{8, 9}};\n"
      "  int e [$] = '{5, 6};\n"
      "  int g [$] = '{10};\n"
      "  int m1 [2][2] = '{'{11, 12}, '{13, 14}};\n"
      "  int m2 [2][2] = '{'{15, 16}, '{17, 18}};\n"
      "  int r [$][$];\n"
      "  int fq [3][$];\n"
      "  int w [$][2];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    repeat (2) begin\n"
      "      c = !c;\n"
      "      r = {c ? qa : qb, e};\n"
      "      $write(\"%p \", r);\n"
      "      r = {e, c ? e : g};\n"
      "      $display(\"%p\", r);\n"
      "      fq = {c ? qa : qc, e};\n"
      "      $write(\"%p %p %p \", fq[0], fq[1], fq[2]);\n"
      "      w = {c ? m1 : m2};\n"
      "      $display(\"%0d %0d %0d %0d %0d\", w.size(), w[0][0], w[0][1],\n"
      "               w[1][0], w[1][1]);\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      "'{'{1, 2}, '{3}, '{5, 6}} '{'{5, 6}, '{5, 6}}\n"
      "'{1, 2} '{3} '{5, 6} 2 11 12 13 14\n"
      "'{'{4}, '{5, 6}} '{'{5, 6}, '{10}}\n"
      "'{7} '{8, 9} '{5, 6} 2 15 16 17 18\n");
}

TEST(ArrayConcatItemSim, ACallItemGivesEachElementOfTheReturnedArray) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int iq_t [$];\n"
      "  typedef int da_t [];\n"
      "  typedef int up_t [3];\n"
      "  typedef int dn_t [2:0];\n"
      "  int calls;\n"
      "  function automatic iq_t fq(int n);\n"
      "    calls++;\n"
      "    return '{n, n + 1};\n"
      "  endfunction\n"
      "  function automatic da_t fd(int n);\n"
      "    return '{n, n + 1};\n"
      "  endfunction\n"
      "  function automatic up_t fu(int n);\n"
      "    return '{n, n + 1, n + 2};\n"
      "  endfunction\n"
      "  function automatic dn_t fn(int n);\n"
      "    return '{n, n + 1, n + 2};\n"
      "  endfunction\n"
      "  function automatic int one(int n);\n"
      "    return n;\n"
      "  endfunction\n"
      "  int q [$];\n"
      "  int d [];\n"
      "  int f [3];\n"
      "  initial begin\n"
      "    q = {fq(1), 5}; $write(\"%p \", q);\n"
      "    q = {5, fq(1)}; $write(\"%p \", q);\n"
      "    q = {fq(1)}; $write(\"%p \", q);\n"
      "    q = {fq(1), fq(3)}; $display(\"%p %0d\", q, calls);\n"
      "    d = {fd(7), fu(10), 5}; $write(\"%p \", d);\n"
      "    q = {fn(20), 5}; $write(\"%p \", q);\n"
      "    q = {one(50), 5}; $display(\"%p\", q);\n"
      "    f = {fq(30), 5}; $write(\"%0d %0d %0d \", f[0], f[1], f[2]);\n"
      "    f = {fu(40)}; $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "  end\n"
      "endmodule\n",
      "'{1, 2, 5} '{5, 1, 2} '{1, 2} '{1, 2, 3, 4} 5\n"
      "'{7, 8, 10, 11, 12, 5} '{20, 21, 22, 5} '{50, 5}\n"
      "30 31 5 40 41 42\n");
}

TEST(ArrayConcatItemSim, ACallItemMayNameAMethodOrAPackageFunction) {
  ExpectPrinted(
      "package pk;\n"
      "  typedef int iq_t [$];\n"
      "  function automatic iq_t pf(int n);\n"
      "    return '{n, n + 1};\n"
      "  endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  typedef int iq_t [$];\n"
      "  class C;\n"
      "    int base = 1;\n"
      "    function iq_t m();\n"
      "      return '{base, base + 1};\n"
      "    endfunction\n"
      "    static function iq_t s(int n);\n"
      "      return '{n, n + 1};\n"
      "    endfunction\n"
      "    function void show();\n"
      "      int n = 9;\n"
      "      int q [$];\n"
      "      q = {m(), n};\n"
      "      $write(\"%p \", q);\n"
      "      q = {n, this.m()};\n"
      "      $display(\"%p\", q);\n"
      "    endfunction\n"
      "  endclass\n"
      "  C o = new;\n"
      "  int q [$];\n"
      "  initial begin\n"
      "    q = {o.m(), C::s(6), pk::pf(8)};\n"
      "    $display(\"%p\", q);\n"
      "    o.base = 3;\n"
      "    o.show();\n"
      "  end\n"
      "endmodule\n",
      "'{1, 2, 6, 7, 8, 9}\n"
      "'{3, 4, 9} '{9, 3, 4}\n");
}

TEST(ArrayConcatItemSim, ACallItemMayReturnStringsRealsOrAnAssociativeArray) {
  ExpectPrinted(
      "module t;\n"
      "  typedef string ss_t [$];\n"
      "  typedef real rr_t [2];\n"
      "  typedef int ia_t [string];\n"
      "  function automatic ss_t fs();\n"
      "    return '{\"ab\", \"cde\"};\n"
      "  endfunction\n"
      "  function automatic rr_t fr();\n"
      "    return '{1.5, 2.5};\n"
      "  endfunction\n"
      "  function automatic ia_t fa();\n"
      "    ia_t held;\n"
      "    held[\"b\"] = 20;\n"
      "    held[\"a\"] = 10;\n"
      "    return held;\n"
      "  endfunction\n"
      "  string s [$];\n"
      "  real r [$];\n"
      "  int q [$];\n"
      "  initial begin\n"
      "    s = {fs(), \"z\"};\n"
      "    $display(\"%0d [%s] [%s] [%s]\", s.size(), s[0], s[1], s[2]);\n"
      "    r = {fr(), 5.5};\n"
      "    $display(\"%0d %.1f %.1f %.1f\", r.size(), r[0], r[1], r[2]);\n"
      "    q = {fa(), 5};\n"
      "    $display(\"%0d %0d %0d\", q.size(), q.sum(), q[2]);\n"
      "  end\n"
      "endmodule\n",
      "3 [ab] [cde] [z]\n"
      "3 1.5 2.5 5.5\n"
      "3 35 5\n");
}

TEST(ArrayConcatItemSim, ACallItemGivesTheRowsOfAReturnedArrayAndRunsOnce) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int row_t [2];\n"
      "  typedef int mat_t [2][2];\n"
      "  int calls;\n"
      "  function automatic mat_t fm(int n);\n"
      "    calls++;\n"
      "    return '{'{n, n + 1}, '{n + 2, n + 3}};\n"
      "  endfunction\n"
      "  function automatic row_t fr(int n);\n"
      "    calls++;\n"
      "    return '{n, n + 1};\n"
      "  endfunction\n"
      "  int q [$];\n"
      "  int w [$][2];\n"
      "  task show();\n"
      "    $write(\"%0d:\", w.size());\n"
      "    for (int i = 0; i < w.size(); i++)\n"
      "      $write(\" %0d %0d\", w[i][0], w[i][1]);\n"
      "    $display(\" calls %0d\", calls);\n"
      "    calls = 0;\n"
      "  endtask\n"
      "  initial begin\n"
      "    w = {fm(1)}; show();\n"
      "    w = {fr(7), fm(11)}; show();\n"
      "    w = {fm(21)[1]}; show();\n"
      "    q = {fm(1)[1], 5};\n"
      "    $display(\"%p %0d\", q, calls);\n"
      "  end\n"
      "endmodule\n",
      "2: 1 2 3 4 calls 1\n"
      "3: 7 8 11 12 13 14 calls 2\n"
      "1: 23 24 calls 1\n"
      "'{3, 4, 5} 1\n");
}

TEST(ArrayConcatItemSim, ALocatorItemFillsAFixedSizeArray) {
  ExpectPrinted(
      "module t;\n"
      "  int a [$] = '{1, 2, 3};\n"
      "  int f [3];\n"
      "  int g [2];\n"
      "  initial begin\n"
      "    f = {a.find with (item > 1), 9};\n"
      "    $display(\"%0d %0d %0d\", f[0], f[1], f[2]);\n"
      "    g = {a.max, 9};\n"
      "    $display(\"%0d %0d\", g[0], g[1]);\n"
      "  end\n"
      "endmodule\n",
      "2 3 9\n"
      "3 9\n");
}

TEST(ArrayConcatItemSim, ALocatorItemWithoutItsWithClauseIsReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  int a [$] = '{1, 2, 3};\n"
      "  int f [2];\n"
      "  initial f = {a.find(x), 9};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "iterator argument without 'with' clause", 4,
                            "7.12"));
}

TEST(ArrayConcatItemSim, AnItemMayReadAStructuresMember) {
  ExpectPrinted(
      "module t;\n"
      "  typedef logic [7:0] b_t;\n"
      "  typedef struct { b_t m [2]; int q [$]; } s_t;\n"
      "  s_t s;\n"
      "  s_t u;\n"
      "  logic [7:0] v [$];\n"
      "  int q [$];\n"
      "  int f [2];\n"
      "  bit c;\n"
      "  initial begin\n"
      "    s.m = '{8'h11, 8'h22};\n"
      "    u.m = '{8'h33, 8'h44};\n"
      "    repeat (2) begin\n"
      "      c = !c;\n"
      "      v = {c ? s.m : u.m, 8'h99};\n"
      "      $display(\"%0d %h %h %h\", v.size(), v[0], v[1], v[2]);\n"
      "    end\n"
      "    s.q = '{4, 5, 6};\n"
      "    q = {s.q.pop_front(), 1};\n"
      "    f = {s.q.pop_front(), 1};\n"
      "    $display(\"%p %0d %0d %0d\", q, f[0], f[1], s.q.size());\n"
      "  end\n"
      "endmodule\n",
      "3 11 22 99\n"
      "3 33 44 99\n"
      "'{4, 1} 5 1 1\n");
}

TEST(ArrayConcatItemSim, AnElementOfAReturnedQueueIsAnItemOfARow) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int iq_t [$];\n"
      "  int w [$][2];\n"
      "  function automatic iq_t made();\n"
      "    iq_t r = '{7, 8};\n"
      "    return r;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    w = '{ '{made()[0], 5}, '{6, made()[1]} };\n"
      "    $display(\"%0d: %0d %0d %0d %0d\", w.size(), w[0][0], w[0][1], "
      "w[1][0],\n"
      "             w[1][1]);\n"
      "  end\n"
      "endmodule\n",
      "2: 7 5 6 8\n");
}

TEST(ArrayConcatItemSim, RowsOfACallThroughANullHandleAreReported) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  typedef int rows_t [$][2];\n"
      "  class C;\n"
      "    int n = 1;\n"
      "    function rows_t rows();\n"
      "      rows_t r = '{'{n, 2}};\n"
      "      return r;\n"
      "    endfunction\n"
      "  endclass\n"
      "  C o;\n"
      "  int r [2] = '{5, 6};\n"
      "  int w [$][2];\n"
      "  initial w = {o.rows(), r};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "method 'rows' called through the null handle 'o'",
                            13, "8.4"));
}

TEST(ArrayConcatItemSim, ATwoDimensionalItemGivesEachOfItsRows) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int mat_t [2][2];\n"
      "  class C;\n"
      "    int g [2][2] = '{'{21, 22}, '{23, 24}};\n"
      "  endclass\n"
      "  typedef struct { int g [2][2]; } s_t;\n"
      "  s_t s;\n"
      "  C o = new;\n"
      "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
      "  int r [2] = '{5, 6};\n"
      "  int w [$][2];\n"
      "  int d [][2];\n"
      "  task show();\n"
      "    $write(\"%0d:\", w.size());\n"
      "    for (int i = 0; i < w.size(); i++)\n"
      "      $write(\" %0d %0d\", w[i][0], w[i][1]);\n"
      "    $display(\"\");\n"
      "  endtask\n"
      "  task show_dynamic();\n"
      "    $write(\"%0d:\", d.size());\n"
      "    for (int i = 0; i < d.size(); i++)\n"
      "      $write(\" %0d %0d\", d[i][0], d[i][1]);\n"
      "    $display(\"\");\n"
      "  endtask\n"
      "  initial begin\n"
      "    s.g = '{'{11, 12}, '{13, 14}};\n"
      "    w = {m}; show();\n"
      "    w = {m, r}; show();\n"
      "    w = {r, m}; show();\n"
      "    w = {s.g}; show();\n"
      "    w = {o.g}; show();\n"
      "    w = {mat_t'{'{7, 8}, '{9, 10}}, r}; show();\n"
      "    w = {m.find(x) with (x[0] > 1), r}; show();\n"
      "    w = {r}; show();\n"
      "    w = {m[1]}; show();\n"
      "    d = {r, m}; show_dynamic();\n"
      "    d = {s.g, r}; show_dynamic();\n"
      "    d = {r, o.g}; show_dynamic();\n"
      "  end\n"
      "endmodule\n",
      "2: 1 2 3 4\n"
      "3: 1 2 3 4 5 6\n"
      "3: 5 6 1 2 3 4\n"
      "2: 11 12 13 14\n"
      "2: 21 22 23 24\n"
      "3: 7 8 9 10 5 6\n"
      "2: 3 4 5 6\n"
      "1: 5 6\n"
      "1: 3 4\n"
      "3: 5 6 1 2 3 4\n"
      "3: 11 12 13 14 5 6\n"
      "3: 5 6 21 22 23 24\n");
}

TEST(ArrayConcatItemSim, ATwoDimensionalItemGivesRowsToAnArrayOfQueues) {
  ExpectPrinted(
      "module t;\n"
      "  int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
      "  int r [2] = '{5, 6};\n"
      "  int g [$][$];\n"
      "  int d [][];\n"
      "  initial begin\n"
      "    g = {m, r};\n"
      "    d = {r, m};\n"
      "    $display(\"%p\", g);\n"
      "    $display(\"%p\", d);\n"
      "  end\n"
      "endmodule\n",
      "'{'{1, 2}, '{3, 4}, '{5, 6}}\n"
      "'{'{5, 6}, '{1, 2}, '{3, 4}}\n");
}

TEST(UnpackedArrayConcatSim, AnOperandOfTheWrongSizeLeavesAMember) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct { string v [2]; } s;\n"
                       "  string from [2] = '{\"a\", \"longer than eight\"};\n"
                       "  logic c;\n"
                       "  initial begin\n"
                       "    s.v = c ? {from[0], from[1]} : from;\n"
                       "    $display(\"%s %s\", s.v[0], s.v[1]);\n"
                       "    s.v = c ? {from, \"c\"} : from;\n"
                       "    s.v = c ? from : {\"c\", from};\n"
                       "    $display(\"%s %s\", s.v[0], s.v[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "a longer than eight\na longer than eight\n");
  for (uint32_t line : {8u, 9u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "unpacked array concatenation size mismatch: "
                              "expected 2 elements, got 3",
                              line, "10.10"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ArrayConcatItemSim, ARandomizeCallIsOneElement) {
  ExpectPrinted(
      "class C;\n"
      "  rand bit [3:0] v;\n"
      "  constraint c { v == 9; }\n"
      "  function void fill();\n"
      "    int q [$];\n"
      "    int d [];\n"
      "    q = {randomize(), 5};\n"
      "    d = {5, randomize()};\n"
      "    $display(\"%p %p %0d\", q, d, v);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C o = new;\n"
      "  initial o.fill();\n"
      "endmodule\n",
      "'{1, 5} '{5, 1} 9\n");
}

TEST(ArrayConcatItemSim, ARowOfAPropertyOfThreeDimensionsGivesItsOwnRows) {
  ExpectPrinted(
      "class C;\n"
      "  int h [2][2][2] = '{'{'{1, 2}, '{3, 4}}, '{'{5, 6}, '{7, 8}}};\n"
      "endclass\n"
      "module t;\n"
      "  C o = new;\n"
      "  int r [2] = '{9, 10};\n"
      "  int w [$][2];\n"
      "  initial begin\n"
      "    w = {r, o.h[1]};\n"
      "    $display(\"%0d\", w.size());\n"
      "    foreach (w[i]) $display(\"%0d %0d\", w[i][0], w[i][1]);\n"
      "  end\n"
      "endmodule\n",
      "3\n"
      "9 10\n"
      "5 6\n"
      "7 8\n");
}

}  // namespace
