#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct MethodRun {
  std::string declared;
  std::string statements;
  std::string printed;
};

void ExpectPrinted(const MethodRun& run) {
  const std::string kDesign = "module t;\n" + run.declared +
                              "  initial begin\n" + run.statements +
                              "  end\nendmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCapture(kDesign, f), run.printed) << kDesign;
  EXPECT_FALSE(f.diag.HasErrors()) << kDesign;
}

TEST(ArraySliceMethods, AReductionTakesTheElementsOfTheSlice) {
  ExpectPrinted({.declared = "  int q[$] = '{5, 3, 4};\n"
                             "  int d[] = '{5, 3, 4};\n"
                             "  int f[3] = '{5, 3, 4};\n",
                 .statements =
                     "    $display(\"%0d %0d %0d\", q[1:2].sum(),\n"
                     "             d[1:2].sum(), f[1:2].sum());\n"
                     "    $display(\"%0d %0d %0d\", q[0:1].product(),\n"
                     "             d[0:1].product(), f[0:1].product());\n"
                     "    $display(\"%0d %0d %0d\", q[0:1].and(),\n"
                     "             d[0:1].or(), f[0:1].xor());\n"
                     "    $display(\"%0d %0d %0d\",\n"
                     "             q[1:2].sum() with (item * 2),\n"
                     "             d[1:2].sum() with (item * 2),\n"
                     "             f[1:2].sum() with (item * 2));\n",
                 .printed = "7 7 7\n15 15 15\n1 7 6\n14 14 14\n"});
}

TEST(ArraySliceMethods, ALocatorSearchesTheElementsOfTheSlice) {
  ExpectPrinted({.declared = "  int q[$] = '{5, 5, 3, 4};\n"
                             "  int d[] = '{5, 5, 3, 4};\n"
                             "  int f[4] = '{5, 5, 3, 4};\n"
                             "  int a[$], b[$], c[$];\n",
                 .statements =
                     "    $display(\"%p %p %p\", q[0:1].min(), d[0:1].min(),\n"
                     "             f[0:1].min());\n"
                     "    $display(\"%p %p %p\", q[2:3].max(), d[2:3].max(),\n"
                     "             f[2:3].max());\n"
                     "    a = q[0:2].unique();\n"
                     "    b = d[0:2].unique();\n"
                     "    c = f[0:2].unique();\n"
                     "    a.sort(); b.sort(); c.sort();\n"
                     "    $display(\"%p %p %p\", a, b, c);\n"
                     "    a = q[1:3].find() with (item > 3);\n"
                     "    b = d[1:3].find() with (item > 3);\n"
                     "    c = f[1:3].find() with (item > 3);\n"
                     "    a.sort(); b.sort(); c.sort();\n"
                     "    $display(\"%p %p %p\", a, b, c);\n"
                     "    $display(\"%p %p %p\",\n"
                     "             q[1:3].find_first() with (item < 5),\n"
                     "             d[1:3].find_first() with (item < 5),\n"
                     "             f[1:3].find_first() with (item < 5));\n"
                     "    $display(\"%p %p %p\",\n"
                     "             q[1:3].find_last() with (item > 3),\n"
                     "             d[1:3].find_last() with (item > 3),\n"
                     "             f[1:3].find_last() with (item > 3));\n",
                 .printed = "'{5} '{5} '{5}\n'{4} '{4} '{4}\n"
                            "'{3, 5} '{3, 5} '{3, 5}\n"
                            "'{4, 5} '{4, 5} '{4, 5}\n"
                            "'{3} '{3} '{3}\n'{4} '{4} '{4}\n"});
}

TEST(ArraySliceMethods, ALocatorSearchesASliceOfHandles) {
  ExpectPrinted({.declared = "  class C;\n"
                             "    int v;\n"
                             "    function new(int n); v = n; endfunction\n"
                             "  endclass\n"
                             "  C a, b, c;\n"
                             "  C h[$], got[$];\n"
                             "  int at[$];\n",
                 .statements =
                     "    a = new(5); b = new(6); c = new(7);\n"
                     "    h = '{a, b, c};\n"
                     "    got = h[0:1].find() with (item.v > 5);\n"
                     "    $display(\"%0d %0d\", got.size(), got[0].v);\n"
                     "    at = h[0:1].find_index() with (item.v > 5);\n"
                     "    $display(\"%p\", at);\n",
                 .printed = "1 6\n'{1}\n"});
}

TEST(ArraySliceMethods, ADiscardedLocatorOfASliceCallsNoMethodOfAnElement) {
  ExpectPrinted(
      {.declared = "  class C;\n"
                   "    int v;\n"
                   "    function new(int n); v = n; endfunction\n"
                   "    function int find(); v = 99; return 1; endfunction\n"
                   "    function int min(); v = 98; return 1; endfunction\n"
                   "  endclass\n"
                   "  C a, b, c;\n"
                   "  C h[$], d[], f[3];\n",
       .statements = "    a = new(5); b = new(6); c = new(7);\n"
                     "    h = '{a, b, c}; d = '{a, b, c}; f = '{a, b, c};\n"
                     "    void'(h[0:1].find() with (item.v > 5));\n"
                     "    void'(d[1:2].min() with (item.v));\n"
                     "    void'(f[0:1].find with (item.v > 5));\n"
                     "    $display(\"%0d %0d %0d\", a.v, b.v, c.v);\n"
                     "    void'(h[1].find());\n"
                     "    void'(f[2].min());\n"
                     "    $display(\"%0d %0d %0d\", a.v, b.v, c.v);\n",
       .printed = "5 6 7\n5 99 98\n"});
}

TEST(ArraySliceMethods, AnIndexOfAQueueSliceCountsFromItsFirstElement) {
  ExpectPrinted(
      {.declared = "  int q[$] = '{5, 5, 3, 4};\n"
                   "  int a[$], b[$];\n",
       .statements =
           "    a = q[1:3].find_index() with (item < 5);\n"
           "    b = q[0:2].unique_index();\n"
           "    a.sort();\n"
           "    $display(\"%p %0d\", a, b.size());\n"
           "    $display(\"%p %p\",\n"
           "             q[1:3].find_first_index() with (item < 5),\n"
           "             q[1:3].find_last_index() with (item < 5));\n",
       .printed = "'{1, 2} 2\n'{1} '{2}\n"});
}

TEST(ArraySliceMethods, AMapTakesTheElementsOfTheSliceInOrder) {
  ExpectPrinted({.declared = "  int q[$] = '{5, 3, 4};\n"
                             "  int d[] = '{5, 3, 4};\n"
                             "  int f[3] = '{5, 3, 4};\n",
                 .statements = "    $display(\"%p %p %p\",\n"
                               "             q[0:1].map() with (item + 1),\n"
                               "             d[0:1].map() with (item + 1),\n"
                               "             f[0:1].map() with (item + 1));\n",
                 .printed = "'{6, 4} '{6, 4} '{6, 4}\n"});
}

TEST(ArraySliceMethods, ASizeCountsTheElementsOfTheSlice) {
  ExpectPrinted({.declared = "  int q[$] = '{5, 5, 3, 4};\n"
                             "  int d[] = '{5, 5, 3, 4};\n"
                             "  int lo = 2, hi = 1;\n",
                 .statements =
                     "    $display(\"%0d %0d %0d %0d %0d\", q[0:1].size(),\n"
                     "             q[1:$].size(), d[0:2].size(),\n"
                     "             q[lo:hi].size(), q[0:1].size);\n"
                     "    hi = 9;\n"
                     "    $display(\"%0d\", q[lo:hi].size());\n",
                 .printed = "2 3 3 0 2\n2\n"});
}

TEST(ArraySliceMethods, AnIndexedSliceRunsUpOrDownFromItsBase) {
  ExpectPrinted({.declared = "  int q[$] = '{5, 5, 3, 4};\n"
                             "  int d[] = '{5, 5, 3, 4};\n"
                             "  int f[4] = '{5, 5, 3, 4};\n",
                 .statements = "    $display(\"%0d %0d %0d\", q[1+:3].sum(),\n"
                               "             d[1+:3].sum(), f[1+:3].sum());\n"
                               "    $display(\"%0d %0d %0d\", q[3-:2].sum(),\n"
                               "             d[3-:2].sum(), f[3-:2].sum());\n",
                 .printed = "12 12 12\n7 7 7\n"});
}

TEST(ArraySliceMethods, ASliceOfADeclaredRangeFollowsItsAddresses) {
  ExpectPrinted({.declared = "  int g[3:0] = '{5, 6, 3, 4};\n"
                             "  int h[2:4] = '{5, 3, 4};\n",
                 .statements =
                     "    $display(\"%0d %0d %0d\", g[2:1].sum(),\n"
                     "             g[2+:2].sum(), g[1-:2].sum());\n"
                     "    $display(\"%0d %0d %0d\", h[3:4].sum(),\n"
                     "             h[2+:2].sum(), h[4-:2].sum());\n"
                     "    $display(\"%p %p %p\", g[2:1].map() with (item),\n"
                     "             g[2:1].find_first() with (item > 0),\n"
                     "             g[2:1].find_last() with (item > 0));\n",
                 .printed = "9 11 7\n7 8 7\n'{6, 3} '{6} '{3}\n"});
}

TEST(ArraySliceMethods, ASliceIsTakenFromAnArrayUnderEachOfItsNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  int q[$];\n"
          "  int d[];\n"
          "  int f[3];\n"
          "endclass\n"
          "module m;\n"
          "  int f[3] = '{5, 3, 4};\n"
          "  int q[$] = '{5, 3, 4};\n"
          "endmodule\n"
          "module t;\n"
          "  m u();\n"
          "  C c;\n"
          "  struct { int f[3]; int q[$]; } s;\n"
          "  int g[2][3] = '{'{1, 2, 3}, '{5, 3, 4}};\n"
          "  int qq[$][$] = '{'{1}, '{5, 3, 4}};\n"
          "  int qf[$][3] = '{'{1, 2, 3}, '{5, 3, 4}};\n"
          "  int aq[string][$];\n"
          "  initial begin\n"
          "    c = new;\n"
          "    c.q = '{5, 3, 4}; c.d = '{5, 3, 4}; c.f = '{5, 3, 4};\n"
          "    s.q = '{5, 3, 4}; s.f = '{5, 3, 4};\n"
          "    aq[\"k\"] = '{5, 3, 4};\n"
          "    #1;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", c.q[1:2].sum(),\n"
          "             c.d[1:2].sum(), c.f[1:2].sum(), s.q[1:2].sum(),\n"
          "             s.f[1:2].sum());\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", u.q[1:2].sum(),\n"
          "             u.f[1:2].sum(), g[1][1:2].sum(), qq[1][1:2].sum(),\n"
          "             qf[1][1:2].sum(), aq[\"k\"][1:2].sum());\n"
          "    $display(\"%p %p %p %p %p\", c.q[1:2].max(),\n"
          "             c.d[1:2].max(), c.f[1:2].max(), s.q[1:2].max(),\n"
          "             s.f[1:2].max());\n"
          "    $display(\"%p %p %p %p %p %p\", u.q[1:2].max(),\n"
          "             u.f[1:2].max(), g[1][1:2].max(), qq[1][1:2].max(),\n"
          "             qf[1][1:2].max(), aq[\"k\"][1:2].max());\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", c.q[1:2].size(),\n"
          "             c.d[1:2].size(), s.q[1:2].size(), u.q[1:2].size(),\n"
          "             qq[1][1:2].size(), aq[\"k\"][1:2].size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "7 7 7 7 7\n7 7 7 7 7 7\n'{4} '{4} '{4} '{4} '{4}\n"
      "'{4} '{4} '{4} '{4} '{4} '{4}\n2 2 2 2 2 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArraySliceMethods, TheElementsOfASliceKeepTheirType) {
  ExpectPrinted({.declared = "  typedef struct { int x; byte y; } p_t;\n"
                             "  string sq[$] = '{\"b\", \"a\", \"c\"};\n"
                             "  string sf[3] = '{\"b\", \"a\", \"c\"};\n"
                             "  real rq[$] = '{2.5, 1.5, 4.5};\n"
                             "  real rf[3] = '{2.5, 1.5, 4.5};\n"
                             "  byte nq[$] = '{-5, -7, 2};\n"
                             "  byte nf[3] = '{-5, -7, 2};\n"
                             "  p_t pq[$];\n"
                             "  p_t pf[3] = '{'{1, 2}, '{20, 3}, '{300, 4}};\n",
                 .statements =
                     "    $display(\"%p %p\", sq[0:1].max(), sf[0:1].max());\n"
                     "    $display(\"%p %p\", rq[0:1].max(), rf[0:1].max());\n"
                     "    $display(\"%p %p\", nq[0:1].max(), nf[0:1].max());\n"
                     "    $display(\"%0d %0d\", nq[0:1].sum(),\n"
                     "             nf[0:1].sum());\n"
                     "    pq.push_back('{1, 2}); pq.push_back('{20, 3});\n"
                     "    pq.push_back('{300, 4});\n"
                     "    $display(\"%0d %0d\", pq[1:2].sum() with (item.x),\n"
                     "             pf[1:2].sum() with (item.x));\n",
                 .printed = "'{\"b\"} '{\"b\"}\n'{2.5} '{2.5}\n'{-5} '{-5}\n"
                            "-12 -12\n320 320\n"});
}

TEST(ArraySliceMethods, ASliceAtAnInvalidPositionHoldsTheValuesOfNoEntry) {
  ExpectPrinted(
      {.declared = "  logic [7:0] w[3] = '{5, 3, 4};\n"
                   "  int f[3] = '{5, 3, 4};\n"
                   "  logic [1:0] p;\n"
                   "  int below = -2;\n",
       .statements =
           "    $display(\"%p %p\", w[p+:2].map() with (item === 8'hxx),\n"
           "             w[below+:2].map() with (item === 8'hxx));\n"
           "    $display(\"%0d %0d\", f[p+:2].sum(), f[below+:2].sum());\n",
       .printed = "'{1, 1} '{1, 1}\n0 0\n"});
}

TEST(ArraySliceMethods, ASliceOfRowsGivesEachRowToTheIterator) {
  ExpectPrinted(
      {.declared = "  int m[3][2] = '{'{1, 2}, '{3, 4}, '{5, 6}};\n"
                   "  int e[3][1:0] = '{'{1, 2}, '{3, 4}, '{5, 6}};\n"
                   "  int qm[$][2] = '{'{1, 2}, '{3, 4}, '{5, 6}};\n"
                   "  int fq[3][$];\n"
                   "  int r[$][2];\n"
                   "  int rq[$][$];\n",
       .statements =
           "    fq[0] = '{1}; fq[1] = '{2, 3}; fq[2] = '{4, 5, 6};\n"
           "    $display(\"%0d\", m[1:2].sum() with (item.sum()));\n"
           "    $display(\"%p\", e[0:1].find() with (item[1] == 3));\n"
           "    r = m[1:2].find() with (item[0] > 3);\n"
           "    $display(\"%0d %0d\", r.size(), r[0][1]);\n"
           "    r = qm[0:1].find() with (item[0] > 1);\n"
           "    $display(\"%0d %0d\", r.size(), r[0][1]);\n"
           "    rq = fq[0:1].find() with (item.size() > 1);\n"
           "    $display(\"%0d %0d\", rq.size(), rq[0][1]);\n",
       .printed = "18\n'{'{3, 4}}\n1 6\n1 4\n1 3\n"});
}

TEST(ArrayConditionalMethods, AKnownConditionGivesTheMethodOneOperand) {
  ExpectPrinted(
      {.declared = "  int q[$] = '{5, 3, 4};\n"
                   "  int r[$] = '{9, 8};\n"
                   "  int f[3] = '{5, 3, 4};\n"
                   "  int g[3] = '{9, 8, 7};\n"
                   "  bit c = 1;\n",
       .statements =
           "    $display(\"%0d %0d %0d %0d\", (c ? q : r).sum(),\n"
           "             (!c ? q : r).sum(), (c ? f : g).sum(),\n"
           "             (!c ? f : g).sum());\n"
           "    $display(\"%p %p %p %p\", (c ? q : r).max(),\n"
           "             (!c ? q : r).max(), (c ? f : g).max(),\n"
           "             (!c ? f : g).max());\n"
           "    $display(\"%0d %0d %0d\", (c ? q : r).size(),\n"
           "             (!c ? q : r).size(), (c ? q : r).min()[0]);\n"
           "    $display(\"%0d %0d\", (c ? (!c ? q : r) : q).sum(),\n"
           "             (c ? q[0:1] : r).sum());\n",
       .printed = "12 17 12 24\n'{5} '{9} '{5} '{9}\n3 2 3\n17 8\n"});
}

TEST(ArrayConditionalMethods, TheConditionAndTheChosenCallRunOnce) {
  ExpectPrinted(
      {.declared = "  typedef int iq_t[$];\n"
                   "  int q[$] = '{5, 3, 4};\n"
                   "  int r[$] = '{9, 8};\n"
                   "  int a[$];\n"
                   "  int x, asked, first, second;\n"
                   "  function bit yes();\n"
                   "    asked++;\n"
                   "    return 1;\n"
                   "  endfunction\n"
                   "  function iq_t one();\n"
                   "    first++;\n"
                   "    return '{5, 3, 4};\n"
                   "  endfunction\n"
                   "  function iq_t two();\n"
                   "    second++;\n"
                   "    return '{9, 8};\n"
                   "  endfunction\n",
       .statements =
           "    x = (yes() ? one() : two()).sum();\n"
           "    $display(\"%0d %0d %0d %0d\", x, asked, first, second);\n"
           "    a = (yes() ? one() : two()).min();\n"
           "    $display(\"%p %0d %0d %0d\", a, asked, first, second);\n"
           "    $display(\"%p\", (yes() ? one() : two()).max());\n"
           "    $display(\"%0d %0d %0d\", asked, first, second);\n"
           "    a = (yes() ? q : r).find() with (item > 4);\n"
           "    $display(\"%p %0d\", a, asked);\n",
       .printed = "12 1 1 0\n'{3} 2 2 0\n'{5}\n3 3 0\n'{5} 4\n"});
}

TEST(ArrayConditionalMethods, AConditionRunsOnceForACallWithoutParentheses) {
  ExpectPrinted({.declared = "  int q[$] = '{5, 3, 4};\n"
                             "  int r[$] = '{9, 8};\n"
                             "  int a[$];\n"
                             "  int x, asked;\n"
                             "  function bit yes();\n"
                             "    asked++;\n"
                             "    return 1;\n"
                             "  endfunction\n",
                 .statements = "    x = (yes() ? q : r).sum;\n"
                               "    $display(\"%0d %0d\", x, asked);\n"
                               "    a = (yes() ? q : r).max;\n"
                               "    $display(\"%p %0d\", a, asked);\n"
                               "    a = (yes() ? q : r).max with (item % 5);\n"
                               "    $display(\"%p %0d\", a, asked);\n",
                 .printed = "12 1\n'{5} 2\n'{4} 3\n"});
}

TEST(ArrayConditionalMethods, AnUnknownConditionMergesElementByElement) {
  ExpectPrinted(
      {.declared = "  int q[$] = '{1, 2, 3};\n"
                   "  int r[$] = '{1, 5, 3};\n"
                   "  int f[3] = '{1, 2, 3};\n"
                   "  int g[3] = '{1, 5, 3};\n"
                   "  int m[2][2] = '{'{1, 2}, '{3, 4}};\n"
                   "  int n[2][2] = '{'{1, 2}, '{3, 9}};\n"
                   "  int qa[$][$] = '{'{1}, '{2, 3}};\n"
                   "  int qb[$][$] = '{'{1}, '{2, 4}};\n"
                   "  int rq[$][$];\n"
                   "  logic u;\n",
       .statements =
           "    $display(\"%0d %0d\", (u ? q : r).sum(), (u ? f : g).sum());\n"
           "    $display(\"%p %p\", (u ? q : r).map() with (item),\n"
           "             (u ? f : g).map() with (item));\n"
           "    $display(\"%0d\", (u ? m : n).sum() with (item.sum()));\n"
           "    rq = (u ? qa : qb).find() with (item.size() == 0);\n"
           "    $display(\"%0d %0d\", rq.size(), rq[0].size());\n",
       .printed = "4 4\n'{1, 0, 3} '{1, 0, 3}\n3\n1 0\n"});
}

TEST(ArrayConditionalMethods, AnUnknownConditionMergesUnequalHandlesToNull) {
  ExpectPrinted({.declared = "  class C;\n"
                             "    int v;\n"
                             "  endclass\n"
                             "  C a, b;\n"
                             "  C p[$];\n"
                             "  C r[$];\n"
                             "  C got[$];\n"
                             "  logic u;\n",
                 .statements =
                     "    a = new; b = new; a.v = 7;\n"
                     "    p.push_back(a); p.push_back(b);\n"
                     "    r.push_back(a); r.push_back(a);\n"
                     "    $display(\"%0d\", (u ? p : r).size());\n"
                     "    got = (u ? p : r).find() with (1);\n"
                     "    $display(\"%0d %0d %0d\", got.size(), got[0].v,\n"
                     "             got[1] == null);\n",
                 .printed = "2\n2 7 1\n"});
}

TEST(ArrayConditionalMethods, AnUnknownConditionMergesAQueueOfMatrices) {
  ExpectPrinted({.declared = "  int a[$][2][2] = '{'{'{1, 2}, '{3, 4}},\n"
                             "                     '{'{5, 6}, '{7, 8}}};\n"
                             "  int b[$][2][2] = '{'{'{1, 2}, '{3, 4}},\n"
                             "                     '{'{5, 6}, '{7, 9}}};\n"
                             "  int r[$][2][2];\n"
                             "  logic u;\n",
                 .statements =
                     "    r = (u ? a : b).find() with (1);\n"
                     "    $display(\"%0d %0d %0d\", r.size(), r[0][1][0],\n"
                     "             r[1][1][0]);\n",
                 .printed = "2 3 0\n"});
}

TEST(ArrayConditionalMethods, APatternInTheConditionBindsForTheFirstOperand) {
  ExpectPrinted(
      {.declared = "  typedef union tagged { void Invalid; int Valid; } vi_t;\n"
                   "  typedef int iq_t[$];\n"
                   "  vi_t v;\n"
                   "  int q[$] = '{5, 3, 4};\n"
                   "  int x;\n",
       .statements =
           "    v = tagged Valid 7;\n"
           "    x = (v matches tagged Valid .n ? iq_t'{n, 1} : q).sum();\n"
           "    $display(\"%0d\", x);\n"
           "    v = tagged Invalid;\n"
           "    x = (v matches tagged Valid .n ? iq_t'{n, 1} : q).sum();\n"
           "    $display(\"%0d\", x);\n",
       .printed = "8\n12\n"});
}

TEST(ArrayConditionalMethods, AnAssociativeOperandKeepsItsIndexes) {
  ExpectPrinted(
      {.declared = "  int a[string];\n"
                   "  int b[string];\n"
                   "  int same[string];\n"
                   "  int r[string];\n"
                   "  bit c = 1;\n"
                   "  logic u;\n",
       .statements =
           "    a[\"a\"] = 1; a[\"b\"] = 2; b[\"a\"] = 10;\n"
           "    same[\"a\"] = 1; same[\"b\"] = 2;\n"
           "    $display(\"%0d %0d %0d\", (c ? a : b).sum(),\n"
           "             (!c ? a : b).sum(), (u ? a : same).sum());\n"
           "    $display(\"%0d %0d %0d\", (c ? a : b).num(),\n"
           "             (!c ? a : b).num(), (u ? a : b).num());\n"
           "    $display(\"%p %p\", (c ? a : b).find_index() with (item == "
           "2),\n"
           "             (u ? a : same).find_index() with (item == 2));\n"
           "    r = (c ? a : b).map() with (item + 1);\n"
           "    $display(\"%0d %0d\", r.num(), r[\"b\"]);\n"
           "    r = (u ? a : same).map() with (item * 2);\n"
           "    $display(\"%0d %0d\", r.num(), r[\"b\"]);\n",
       .printed = "3 10 3\n2 1 0\n'{\"b\"} '{\"b\"}\n2 3\n2 4\n"});
}

TEST(ArrayCastMethods, AMethodActsOnTheArrayTheCastGives) {
  ExpectPrinted({.declared = "  typedef int iq_t[$];\n"
                             "  typedef int i3_t[3];\n"
                             "  int q[$] = '{5, 3, 4};\n"
                             "  int d[] = '{5, 3, 4};\n"
                             "  bit c = 1;\n",
                 .statements =
                     "    $display(\"%0d %0d %0d\", iq_t'{5, 3, 4}.sum(),\n"
                     "             i3_t'{5, 3, 4}.sum(), iq_t'(d).sum());\n"
                     "    $display(\"%p %p %p\", iq_t'{5, 3, 4}.min(),\n"
                     "             i3_t'{5, 3, 4}.min(), iq_t'(d).min());\n"
                     "    $display(\"%p %0d\", iq_t'({32'd5, 32'd3}).min(),\n"
                     "             iq_t'({32'd5, 32'd3}).size());\n"
                     "    $display(\"%0d\", (c ? iq_t'{9, 8} : q).sum());\n",
                 .printed = "12 12 12\n'{3} '{3} '{3}\n'{3} 2\n17\n"});
}

TEST(ArraySliceMethods, AMethodWithoutParenthesesActsOnAnUnnamedArray) {
  ExpectPrinted(
      {.declared = "  typedef int iq_t[$];\n"
                   "  int q[$] = '{5, 3, 4};\n"
                   "  int f[3] = '{5, 3, 4};\n"
                   "  int r[$] = '{9, 8};\n"
                   "  int a[$], b[$];\n"
                   "  bit c = 1;\n",
       .statements =
           "    $display(\"%0d %0d %0d %0d\", q[1:2].sum, f[1:2].sum,\n"
           "             (!c ? q : r).sum, iq_t'{5, 3, 4}.sum);\n"
           "    $display(\"%0d %0d\", q[1:2].sum with (item * 2),\n"
           "             (!c ? q : r).sum with (item * 2));\n"
           "    a = q[1:2].min;\n"
           "    b = (!c ? q : r).min with (item);\n"
           "    $display(\"%p %p\", a, b);\n",
       .printed = "7 7 17 12\n14 34\n'{3} '{8}\n"});
}

TEST(ArraySliceMethods, ACallInTheIndexOfTheSliceRunsOnce) {
  ExpectPrinted({.declared = "  int q[$] = '{5, 3, 4};\n"
                             "  int f[3] = '{5, 3, 4};\n"
                             "  int a[$];\n"
                             "  int x, calls;\n"
                             "  function int at();\n"
                             "    calls++;\n"
                             "    return 1;\n"
                             "  endfunction\n",
                 .statements = "    x = q[at():2].sum();\n"
                               "    $display(\"%0d %0d\", x, calls);\n"
                               "    x = f[at()+:2].sum();\n"
                               "    $display(\"%0d %0d\", x, calls);\n"
                               "    a = f[at()+:2].min();\n"
                               "    $display(\"%p %0d\", a, calls);\n"
                               "    $display(\"%p\", q[at():2].max());\n"
                               "    $display(\"%0d\", calls);\n",
                 .printed = "7 1\n7 2\n'{3} 3\n'{4}\n4\n"});
}

TEST(ArrayMethodIterators, TheIteratorIsMeasuredBesideALikeNamedDeclaration) {
  SimFixture f;
  auto out = RunCaptureAllTops(
      "interface class IC;\n"
      "endclass\n"
      "module bits_of_a_handle;\n"
      "  int a [3] = '{1, 2, 3};\n"
      "  chandle x, item;\n"
      "  initial #1 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with ($bits(x)),\n"
      "      a.sum() with ($bits(item)),\n"
      "      a.sum with ($bits(item)));\n"
      "endmodule\n"
      "module bits_of_a_type;\n"
      "  int a [2][4] = '{'{1, 2, 3, 4}, '{5, 6, 7, 8}};\n"
      "  typedef int x [];\n"
      "  typedef int item [];\n"
      "  initial #2 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with ($bits(x)),\n"
      "      a.sum() with ($bits(item)),\n"
      "      a.sum with ($bits(item)));\n"
      "endmodule\n"
      "module bits_of_an_object;\n"
      "  int a [3] = '{1, 2, 3};\n"
      "  IC x, item;\n"
      "  initial #3 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with ($bits(x)),\n"
      "      a.sum() with ($bits(item)),\n"
      "      a.sum with ($bits(item)));\n"
      "endmodule\n"
      "module seed;\n"
      "  int a [3] = '{1, 2, 3};\n"
      "  string x, item;\n"
      "  initial #4 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with ($bits($random(x))),\n"
      "      a.sum() with ($bits($random(item))),\n"
      "      a.sum with ($bits($random(item))));\n"
      "endmodule\n"
      "module size_of_a_type;\n"
      "  int a [2][4] = '{'{1, 2, 3, 4}, '{5, 6, 7, 8}};\n"
      "  typedef int x [];\n"
      "  typedef int item [];\n"
      "  initial #5 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with ($size(x)),\n"
      "      a.sum() with ($size(item)),\n"
      "      a.sum with ($size(item)));\n"
      "endmodule\n"
      "module size_of_a_dimension;\n"
      "  int a [2][3][5];\n"
      "  int x [3][], item [3][];\n"
      "  initial #6 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with ($size(x, 2)),\n"
      "      a.sum() with ($size(item, 2)),\n"
      "      a.sum with ($size(item, 2)));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out,
            "96 96 96\n"
            "256 256 256\n"
            "96 96 96\n"
            "96 96 96\n"
            "8 8 8\n"
            "10 10 10\n");
}

TEST(ArrayMethodIterators,
     TheIteratorIndexesAnAssociativeArrayBesideALikeNamedVariable) {
  SimFixture f;
  auto out = RunCaptureAllTops(
      "module real_index;\n"
      "  int a [3] = '{1, 2, 3};\n"
      "  int m [int] = '{1: 10, 2: 20, 3: 30};\n"
      "  real x, item;\n"
      "  initial #1 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with (m[x]),\n"
      "      a.sum() with (m[item]),\n"
      "      a.sum with (m[item]));\n"
      "endmodule\n"
      "module string_index;\n"
      "  string a [2] = '{\"a\", \"b\"};\n"
      "  int m [string] = '{\"a\": 4, \"b\": 5};\n"
      "  int x, item;\n"
      "  string q [$];\n"
      "  initial begin\n"
      "    #2;\n"
      "    q = a.find(x) with (m[x] == 5);\n"
      "    $display(\"%0d %s\", q.size(), q[0]);\n"
      "    q = a.find() with (m[item] == 5);\n"
      "    $display(\"%0d %s\", q.size(), q[0]);\n"
      "    q = a.find with (m[item] == 5);\n"
      "    $display(\"%0d %s\", q.size(), q[0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out,
            "60 60 60\n"
            "1 b\n"
            "1 b\n"
            "1 b\n");
}

TEST(ArrayMethodIterators,
     TheIteratorIndexesAnAssociativeArrayBesideOtherKindsOfLikeNamedVariable) {
  SimFixture f;
  auto out = RunCaptureAllTops(
      "class K;\n"
      "endclass\n"
      "class D;\n"
      "endclass\n"
      "module named_type;\n"
      "  typedef real r;\n"
      "  int a [3] = '{1, 2, 3};\n"
      "  int m [int] = '{1: 10, 2: 20, 3: 30};\n"
      "  r x, item;\n"
      "  initial #1 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with (m[x]),\n"
      "      a.sum() with (m[item]),\n"
      "      a.sum with (m[item]));\n"
      "endmodule\n"
      "module object_as_the_index;\n"
      "  K a [2];\n"
      "  int m [K];\n"
      "  D x, item;\n"
      "  K q1 [$], q2 [$], q3 [$];\n"
      "  initial begin\n"
      "    #2;\n"
      "    a[0] = new;\n"
      "    a[1] = new;\n"
      "    m[a[0]] = 3;\n"
      "    m[a[1]] = 4;\n"
      "    q1 = a.find(x) with (m[x] == 4);\n"
      "    q2 = a.find() with (m[item] == 4);\n"
      "    q3 = a.find with (m[item] == 4);\n"
      "    $display(\"%0d %0d %0d\", q1.size(), q2.size(), q3.size());\n"
      "  end\n"
      "endmodule\n"
      "module variable_of_the_block;\n"
      "  int a [3] = '{1, 2, 3};\n"
      "  int m [int] = '{1: 10, 2: 20, 3: 30};\n"
      "  initial begin\n"
      "    real x, item;\n"
      "    #3;\n"
      "    $display(\"%0d %0d %0d\",\n"
      "        a.sum(x) with (m[x]),\n"
      "        a.sum() with (m[item]),\n"
      "        a.sum with (m[item]));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out,
            "60 60 60\n"
            "1 1 1\n"
            "60 60 60\n");
}

TEST(ArrayMethodIterators,
     AMemberOfTheIteratorIndexesAnAssociativeArrayBesideALikeNamedStructure) {
  SimFixture f;
  auto out = RunCapture(
      "module member_as_the_index;\n"
      "  typedef struct packed {int f;} st;\n"
      "  st a [2] = '{'{1}, '{2}};\n"
      "  int m [int] = '{1: 10, 2: 20};\n"
      "  struct {real f;} x, item;\n"
      "  initial #1 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with (m[x.f]),\n"
      "      a.sum() with (m[item.f]),\n"
      "      a.sum with (m[item.f]));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "30 30 30\n");
}

TEST(ArrayMethodIterators,
     AnArrayInTheIteratorIsIndexedBesideALikeNamedStructure) {
  SimFixture f;
  auto out = RunCapture(
      "module array_in_a_member;\n"
      "  typedef struct {int m [2];} row;\n"
      "  row a [2] = '{'{'{1, 2}}, '{'{3, 4}}};\n"
      "  struct {int m [string];} x, item;\n"
      "  row q1 [$], q2 [$], q3 [$];\n"
      "  initial begin\n"
      "    #1;\n"
      "    q1 = a.find(x) with (x.m[1] == 4);\n"
      "    q2 = a.find() with (item.m[1] == 4);\n"
      "    q3 = a.find with (item.m[1] == 4);\n"
      "    $display(\"%0d %0d %0d\", q1.size(), q2.size(), q3.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "1 1 1\n");
}

TEST(ArrayMethodIterators,
     TheIteratorIsReadOutsideAProcedureBesideALikeNamedVariable) {
  SimFixture f;
  auto out = RunCaptureAllTops(
      "class K;\n"
      "  int f;\n"
      "endclass\n"
      "interface I;\n"
      "  logic [31:0] v;\n"
      "endinterface\n"
      "module member;\n"
      "  typedef struct packed {int f;} st;\n"
      "  st a [2] = '{'{3}, '{4}};\n"
      "  K x, item;\n"
      "  wire [31:0] y1, y2, y3;\n"
      "  assign y1 = a.sum(x) with (x.f);\n"
      "  assign y2 = a.sum() with (item.f);\n"
      "  assign y3 = a.sum with (item.f);\n"
      "  initial #2 $display(\"%0d %0d %0d\", y1, y2, y3);\n"
      "endmodule\n"
      "module driven;\n"
      "  int a [3] = '{1, 2, 3};\n"
      "  virtual I x, item;\n"
      "  wire [31:0] y1, y2, y3;\n"
      "  assign y1 = a.sum(x) with (x * 2);\n"
      "  assign y2 = a.sum() with (item * 2);\n"
      "  assign y3 = a.sum with (item * 2);\n"
      "  initial #3 $display(\"%0d %0d %0d\", y1, y2, y3);\n"
      "endmodule\n"
      "module combinational;\n"
      "  int a [3] = '{1, 2, 3};\n"
      "  virtual I x, item;\n"
      "  int y1, y2, y3;\n"
      "  always_comb y1 = a.sum(x) with (x * 2);\n"
      "  always_comb y2 = a.sum() with (item * 2);\n"
      "  always_comb y3 = a.sum with (item * 2);\n"
      "  initial #4 $display(\"%0d %0d %0d\", y1, y2, y3);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out,
            "7 7 7\n"
            "12 12 12\n"
            "12 12 12\n");
}

TEST(ArrayMethodIterators,
     TheIteratorIsPassedByReferenceBesideALikeNamedVariable) {
  SimFixture f;
  auto out = RunCaptureAllTops(
      "module whole;\n"
      "  int a [3] = '{1, 2, 3};\n"
      "  logic [7:0] x, item;\n"
      "  function automatic int f(ref int v);\n"
      "    return v + 1;\n"
      "  endfunction\n"
      "  initial #1 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with (f(x)),\n"
      "      a.sum() with (f(item)),\n"
      "      a.sum with (f(item)));\n"
      "endmodule\n"
      "module element;\n"
      "  int a [2][4] = '{'{1, 2, 3, 4}, '{5, 6, 7, 8}};\n"
      "  logic [7:0] x, item;\n"
      "  function automatic int f(ref int v);\n"
      "    return v + 1;\n"
      "  endfunction\n"
      "  initial #2 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with (f(x[1])),\n"
      "      a.sum() with (f(item[1])),\n"
      "      a.sum with (f(item[1])));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out,
            "9 9 9\n"
            "10 10 10\n");
}

TEST(ArrayMethodIterators,
     DISABLED_TheIteratorIsReadBesideALikeNamedArrayOfVariableSize) {
  SimFixture f;
  auto out = RunCaptureAllTops(
      "module size_of_a_string_index;\n"
      "  int a [2][4] = '{'{1, 2, 3, 4}, '{5, 6, 7, 8}};\n"
      "  int x [string], item [string];\n"
      "  initial #1 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with ($size(x)),\n"
      "      a.sum() with ($size(item)),\n"
      "      a.sum with ($size(item)));\n"
      "endmodule\n"
      "module string_indexed_base;\n"
      "  int a [2][4] = '{'{1, 2, 3, 4}, '{5, 6, 7, 8}};\n"
      "  int x [string], item [string];\n"
      "  initial #2 $display(\"%0d %0d %0d\",\n"
      "      a.sum(x) with (x[1]),\n"
      "      a.sum() with (item[1]),\n"
      "      a.sum with (item[1]));\n"
      "endmodule\n"
      "module element;\n"
      "  int a [2][4] = '{'{1, 2, 3, 4}, '{5, 6, 7, 8}};\n"
      "  int x [], item [];\n"
      "  wire [31:0] y1, y2, y3;\n"
      "  assign y1 = a.sum(x) with (x[1]);\n"
      "  assign y2 = a.sum() with (item[1]);\n"
      "  assign y3 = a.sum with (item[1]);\n"
      "  initial #3 $display(\"%0d %0d %0d\", y1, y2, y3);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out,
            "8 8 8\n"
            "8 8 8\n"
            "8 8 8\n");
}

}  // namespace
