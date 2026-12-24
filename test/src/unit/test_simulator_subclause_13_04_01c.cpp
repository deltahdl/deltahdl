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

constexpr const char* kBoundedReturns =
    "module t;\n"
    "  typedef struct { int v; int w; } s_t;\n"
    "  typedef int up_t [1:3];\n"
    "  typedef int dn_t [3:1];\n"
    "  typedef int ng_t [-1:1];\n"
    "  typedef int ct_t [3];\n"
    "  typedef logic [3:0] lg_t [3:1];\n"
    "  typedef s_t sa_t [-1:1];\n"
    "  typedef s_t sd_t [2:1];\n"
    "  typedef int n2_t [-1:0][2];\n"
    "  function automatic up_t fu(); return '{1, 2, 3}; endfunction\n"
    "  function automatic dn_t fd(); return '{4, 5, 6}; endfunction\n"
    "  function automatic ng_t fn(); return '{7, 8, 9}; endfunction\n"
    "  function automatic ct_t fc(); return '{10, 11, 12}; endfunction\n"
    "  function automatic lg_t fl(); return '{1, 2, 3}; endfunction\n"
    "  function automatic sa_t fs(); return '{'{21, 1}, '{22, 2}, '{23, 3}}; "
    "endfunction\n"
    "  function automatic sd_t fsd(); return '{'{41, 4}, '{42, 5}}; "
    "endfunction\n"
    "  function automatic n2_t f2(); return '{'{31, 32}, '{33, 34}}; "
    "endfunction\n"
    "  int q [$];\n"
    "  int d [];\n"
    "  int f [4];\n"
    "  int r [2], s [2];\n"
    "  logic [3:0] lq [$];\n"
    "  initial begin\n";

void ExpectPrintedByBoundedReturns(const std::string& body,
                                   const std::string& expected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(kBoundedReturns + body + "  end\nendmodule\n", f),
            expected);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitVariableSim, AnItemSelectsFromACallByTheBoundsOfItsType) {
  ExpectPrintedByBoundedReturns(
      "    q = {fu()[1], fu()[2], fu()[3], fd()[3], fd()[2], fd()[1]};\n"
      "    $display(\"%p\", q);\n"
      "    d = {fn()[-1], fn()[0], fn()[1], fc()[0], fc()[2]};\n"
      "    $display(\"%p\", d);\n"
      "    f = {fd()[3], fd()[1], fn()[-1], fn()[1]};\n"
      "    $display(\"%0d %0d %0d %0d\", f[0], f[1], f[2], f[3]);\n"
      "    q = {fd()[3:2], fn()[0:1]};\n"
      "    $display(\"%p\", q);\n",
      "'{1, 2, 3, 4, 5, 6}\n"
      "'{7, 8, 9, 10, 12}\n"
      "4 6 7 9\n"
      "'{4, 5, 8, 9}\n");
}

TEST(ImplicitVariableSim, ASelectFromACallUsesTheBoundsOfItsType) {
  ExpectPrintedByBoundedReturns(
      "    $display(\"%0d %0d %0d %0d\", fu()[1], fu()[3], fd()[3], fd()[1]);\n"
      "    $display(\"%0d %0d %0d\", fn()[-1], fn()[1], fc()[0]);\n"
      "    $display(\"%0d %0d\", fs()[-1].v, fs()[1].v);\n"
      "    $display(\"%0d %0d\", fsd()[2].v, fsd()[1].w);\n"
      "    r = f2()[-1];\n"
      "    s = f2()[0];\n"
      "    $display(\"%0d %0d %0d %0d\", r[0], r[1], s[0], s[1]);\n",
      "1 3 4 6\n"
      "7 9 10\n"
      "21 23\n"
      "41 5\n"
      "31 32 33 34\n");
}

TEST(ImplicitVariableSim, AnIndexOutsideTheBoundsOfACallsTypeReadsNoElement) {
  ExpectPrintedByBoundedReturns(
      "    q = {fu()[0], fu()[4], fd()[0], fn()[-2], fn()[2], fc()[3]};\n"
      "    $display(\"%p\", q);\n"
      "    lq = {fl()[3], fl()[0]};\n"
      "    $display(\"%b %b\", lq[0], lq[1]);\n"
      "    $display(\"%0d %0d %b\", fd()[4], fn()[-2], fl()[4]);\n"
      "    $display(\"%0d %0d\", fs()[-2].v, fs()[2].v);\n"
      "    $display(\"%0d %0d\", fsd()[3].v, fsd()[0].w);\n"
      "    r = f2()[-2];\n"
      "    s = f2()[1];\n"
      "    $display(\"%0d %0d %0d %0d\", r[0], r[1], s[0], s[1]);\n",
      "'{0, 0, 0, 0, 0, 0}\n"
      "0001 xxxx\n"
      "0 0 xxxx\n"
      "0 0\n"
      "0 0\n"
      "0 0 0 0\n");
}

constexpr const char* kArrayMethodDesign =
    "module t;\n"
    "  typedef int iq_t [$];\n"
    "  typedef int im_t [string];\n"
    "  int calls, made;\n"
    "  im_t names;\n"
    "  class C;\n"
    "    int base;\n"
    "    int past [$] = '{4, 6};\n"
    "    C peer;\n"
    "    C kids [$];\n"
    "    function new(int b); base = b; endfunction\n"
    "    virtual function iq_t m();\n"
    "      calls++;\n"
    "      return '{base, base + 1};\n"
    "    endfunction\n"
    "    function int one(); calls++; return base; endfunction\n"
    "    function im_t tab(); calls++; return names; endfunction\n"
    "    function C me(); return this; endfunction\n"
    "    function iq_t size(); return '{8, 8, 8}; endfunction\n"
    "    function iq_t pop_front(); calls++; return '{6, base}; endfunction\n"
    "  endclass\n"
    "  class D extends C;\n"
    "    function new(int b); super.new(b); endfunction\n"
    "    virtual function iq_t m();\n"
    "      calls++;\n"
    "      return '{base, 0, base};\n"
    "    endfunction\n"
    "  endclass\n"
    "  C ha [2];\n"
    "  C hq [$];\n"
    "  C hs [string];\n"
    "  D d = new(5);\n"
    "  function C mk(); made++; return ha[0]; endfunction\n"
    "  int q [$];\n"
    "  int e [];\n"
    "  int f [3];\n"
    "  int x;\n"
    "  task show();\n"
    "    $display(\"%p %0d %0d\", q, calls, made);\n"
    "    calls = 0;\n"
    "    made = 0;\n"
    "  endtask\n"
    "  initial begin\n"
    "    ha[0] = new(1);\n"
    "    ha[0].peer = d;\n"
    "    ha[1] = d;\n"
    "    hq.push_back(ha[0]);\n"
    "    hs[\"k\"] = d;\n"
    "    names[\"k\"] = 7;\n";

void ExpectPrintedByArrayMethods(const std::string& body,
                                 const std::string& expected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(kArrayMethodDesign + body + "  end\nendmodule\n", f),
            expected);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitVariableSim, AnElementsMethodGivesTheWholeArrayItReturns) {
  ExpectPrintedByArrayMethods(
      "    q = ha[0].m(); show();\n"
      "    q = ha[1].m(); show();\n"
      "    q = hq[0].m(); show();\n"
      "    q = hs[\"k\"].m(); show();\n"
      "    q = ha[0].peer.m(); show();\n",
      "'{1, 2} 1 0\n"
      "'{5, 0, 5} 1 0\n"
      "'{1, 2} 1 0\n"
      "'{5, 0, 5} 1 0\n"
      "'{5, 0, 5} 1 0\n");
}

TEST(ImplicitVariableSim, AMethodOfACallsObjectGivesTheWholeArrayItReturns) {
  ExpectPrintedByArrayMethods(
      "    q = mk().m(); show();\n"
      "    q = mk().me().m(); show();\n"
      "    q = mk().peer.m(); show();\n"
      "    q = hq.pop_front().m(); show();\n"
      "    $display(\"%0d\", hq.size());\n",
      "'{1, 2} 1 1\n"
      "'{1, 2} 1 1\n"
      "'{5, 0, 5} 1 1\n"
      "'{1, 2} 1 0\n"
      "0\n");
}

TEST(ImplicitVariableSim, AnArrayMethodOfAnyReceiverFillsEachKindOfArray) {
  ExpectPrintedByArrayMethods(
      "    e = ha[0].m();\n"
      "    f = ha[1].m();\n"
      "    $write(\"%p %0d %0d %0d \", e, f[0], f[1], f[2]);\n"
      "    e = mk().m();\n"
      "    f = mk().peer.m();\n"
      "    $display(\"%p %0d %0d %0d\", e, f[0], f[1], f[2]);\n"
      "    calls = 0; made = 0;\n"
      "    q = {9, ha[1].m(), mk().m()}; show();\n"
      "    q = {ha[0].one(), ha[1].one()}; show();\n",
      "'{1, 2} 5 0 5 '{1, 2} 5 0 5\n"
      "'{9, 5, 0, 5, 1, 2} 2 1\n"
      "'{1, 5} 2 0\n");
}

TEST(ImplicitVariableSim, AnArraysOwnMethodIsNotTakenForItsElementsMethod) {
  ExpectPrintedByArrayMethods(
      "    ha[0].kids.push_back(d);\n"
      "    q = {mk().kids.size(), 3}; show();\n"
      "    q = {mk().kids[0].size(), 3}; show();\n"
      "    q = {ha[0].kids.size(), 3}; show();\n",
      "'{1, 3} 0 1\n"
      "'{8, 8, 8, 3} 0 1\n"
      "'{1, 3} 0 0\n");
}

TEST(ImplicitVariableSim, ASelectOfAMethodsResultRunsTheMethodOnce) {
  ExpectPrintedByArrayMethods(
      "    x = ha[1].one()[2];\n"
      "    $display(\"%0d %0d %0d\", x, calls, made);\n"
      "    x = ha[1].one()[2:1];\n"
      "    $display(\"%0d %0d %0d\", x, calls, made);\n"
      "    x = mk().m()[1];\n"
      "    $display(\"%0d %0d %0d\", x, calls, made);\n"
      "    x = 10 + mk().peer.m()[2];\n"
      "    $display(\"%0d %0d %0d\", x, calls, made);\n"
      "    x = mk().tab()[\"k\"];\n"
      "    $display(\"%0d %0d %0d\", x, calls, made);\n"
      "    x = mk().past.pop_front()[2];\n"
      "    $display(\"%0d %0d %0d\", x, ha[0].past.size(), made);\n",
      "1 1 0\n"
      "2 2 0\n"
      "2 3 1\n"
      "15 4 2\n"
      "7 5 3\n"
      "1 1 4\n");
}

TEST(ImplicitVariableSim, AMethodNamedAsAQueuesPopIsItsObjectsOwn) {
  ExpectPrintedByArrayMethods(
      "    q = d.pop_front(); show();\n"
      "    q = ha[0].pop_front(); show();\n"
      "    q = {d.pop_front(), 3}; show();\n"
      "    q = {ha[0].pop_front(), 3}; show();\n",
      "'{6, 5} 1 0\n"
      "'{6, 1} 1 0\n"
      "'{6, 5, 3} 1 0\n"
      "'{6, 1, 3} 1 0\n");
}

TEST(ImplicitVariableSim, ASelectOfABuiltInFunctionsResultReadsItsBits) {
  ExpectPrintedByArrayMethods(
      "    x = $clog2(d.base + 4)[2]; $display(\"%0d\", x);\n"
      "    x = $clog2(d.base + 4)[1]; $display(\"%0d\", x);\n"
      "    x = $clog2(d.base + 4)[2:1]; $display(\"%0d\", x);\n"
      "    x = randomize(calls)[0]; $display(\"%0d\", x);\n"
      "    x = randomize(calls)[1]; $display(\"%0d\", x);\n"
      "    x = std::randomize(calls)[1:0]; $display(\"%0d\", x);\n",
      "1\n0\n2\n1\n0\n1\n");
}

constexpr const char* kIndexDesign =
    "module t;\n"
    "  typedef struct { int n; int a [3]; } s_t;\n"
    "  int calls, i, x;\n"
    "  logic lx;\n"
    "  logic [1:0] xi = 2'bx1;\n"
    "  class C;\n"
    "    int v;\n"
    "    int a [3] = '{1, 2, 3};\n"
    "    int m [2][2] = '{'{1, 2}, '{3, 4}};\n"
    "    function new(int n); v = n; endfunction\n"
    "    function int me(); return v; endfunction\n"
    "    function void put(); x = v + 10; endfunction\n"
    "    task take(); #1 x = v + 20; endtask\n"
    "  endclass\n"
    "  int m [3][3] = '{'{1, 2, 3}, '{2, 5, 6}, '{3, 6, 9}};\n"
    "  logic [7:0] mem [3] = '{8'h0f, 8'hf0, 8'haa};\n"
    "  logic [1:0][3:0] p [2];\n"
    "  int ql [$] = '{4, 5, 6};\n"
    "  int qq [$][$] = '{'{1, 2, 3}, '{2, 5, 6}, '{3, 6, 9}};\n"
    "  int qr [$];\n"
    "  int dd [][];\n"
    "  int aa [int];\n"
    "  int aq [int][$];\n"
    "  s_t s [2];\n"
    "  C o = new(7);\n"
    "  C oa [2];\n"
    "  int r [3];\n"
    "  function automatic int f(); calls++; return calls - 1; endfunction\n"
    "  function automatic int g(int n);\n"
    "    if (n == 0) return 0;\n"
    "    return m[f()][g(n - 1)];\n"
    "  endfunction\n"
    "  function automatic int add(int n); return n + 10; endfunction\n"
    "  function automatic int total(int w [3]);\n"
    "    return w[0] + w[1] + w[2];\n"
    "  endfunction\n"
    "  task show();\n"
    "    $display(\"%0d %0d\", x, calls);\n"
    "    calls = 0;\n"
    "  endtask\n"
    "  initial begin\n"
    "    dd = new[2];\n"
    "    dd[0] = new[2];\n"
    "    dd[0][1] = 2;\n"
    "    dd[1] = new[2];\n"
    "    dd[1][1] = 5;\n"
    "    p[0] = 8'h12;\n"
    "    p[1] = 8'h34;\n"
    "    s[0].n = 5;\n"
    "    s[0].a[1] = 2;\n"
    "    s[1].n = 6;\n"
    "    s[1].a[0] = 2;\n"
    "    aa[0] = 2;\n"
    "    aa[1] = 1;\n"
    "    aq[0] = '{1, 2};\n"
    "    aq[1] = '{3, 4};\n"
    "    oa[0] = new(5);\n"
    "    oa[1] = new(6);\n";

void ExpectPrintedByIndexes(const std::string& body,
                            const std::string& expected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(kIndexDesign + body + "  end\nendmodule\n", f),
            expected);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ImplicitVariableSim, ACallInAnIndexOfAFixedSizeArrayRunsOnce) {
  ExpectPrintedByIndexes(
      "    x = m[0][f()]; show();\n"
      "    x = m[f()][0]; show();\n"
      "    x = m[f()][f()]; show();\n"
      "    x = m[0][f()] + m[f()][0]; show();\n"
      "    x = m[f()][7]; show();\n"
      "    x = m[5][f()]; show();\n"
      "    x = m[xi][f()]; show();\n",
      "1 1\n1 1\n2 2\n3 2\n0 1\n0 1\n0 1\n");
}

TEST(ImplicitVariableSim, ACallInAnIndexOfAPackedElementRunsOnce) {
  ExpectPrintedByIndexes(
      "    x = mem[f()][3]; show();\n"
      "    x = mem[f()][3:0]; show();\n"
      "    x = mem[0][f()]; show();\n"
      "    x = mem[0][f() +: 4]; show();\n"
      "    x = p[f()][1]; show();\n"
      "    x = p[f()][0][1]; show();\n"
      "    lx = mem[f()][9];\n"
      "    $display(\"%b %0d\", lx, calls);\n",
      "1 1\n15 1\n1 1\n15 1\n1 1\n1 1\nx 1\n");
}

TEST(ImplicitVariableSim, ACallInAnIndexOfAQueueOrAssociativeArrayRunsOnce) {
  ExpectPrintedByIndexes(
      "    x = ql[f()]; show();\n"
      "    x = qq[f()][1]; show();\n"
      "    x = qq[1][f()]; show();\n"
      "    x = ql[$ - f()]; show();\n"
      "    x = qq[$ - f()][0]; show();\n"
      "    x = dd[f()][1]; show();\n"
      "    x = aa[f()][1]; show();\n"
      "    x = aq[f()][1]; show();\n",
      "4 1\n2 1\n2 1\n6 1\n3 1\n2 1\n1 1\n2 1\n");
}

TEST(ImplicitVariableSim, ACallInAnIndexBeforeAMemberRunsOnce) {
  ExpectPrintedByIndexes(
      "    x = s[f()].n; show();\n"
      "    x = s[f()].a[f()]; show();\n"
      "    x = o.a[f()]; show();\n"
      "    x = o.m[f()][1]; show();\n"
      "    x = oa[f()].v; show();\n"
      "    x = oa[f()].a[2]; show();\n",
      "5 1\n2 2\n1 1\n2 1\n5 1\n3 1\n");
}

TEST(ImplicitVariableSim, ACallInAnIndexBeforeAMethodRunsOnce) {
  ExpectPrintedByIndexes(
      "    x = oa[f()].me(); show();\n"
      "    oa[f()].put(); show();\n"
      "    oa[f()].take(); show();\n"
      "    x = qq[f()].size(); show();\n"
      "    x = qq[f()].pop_front(); show();\n"
      "    $display(\"%p\", qq);\n",
      "5 1\n15 1\n25 1\n3 1\n1 1\n"
      "'{'{2, 3}, '{2, 5, 6}, '{3, 6, 9}}\n");
}

TEST(ImplicitVariableSim, ACallInAnIndexRunsOnceWhereverTheValueGoes) {
  ExpectPrintedByIndexes(
      "    x = add(m[0][f()]); show();\n"
      "    x = total(m[f()]); show();\n"
      "    r = m[f()]; x = r[1]; show();\n"
      "    qr = qq[f()]; x = qr[1]; show();\n"
      "    x <= m[0][f()]; #1 show();\n"
      "    r <= m[f()]; #1 x = r[2]; show();\n",
      "11 1\n6 1\n2 1\n2 1\n1 1\n3 1\n");
}

TEST(ImplicitVariableSim, ACallInAnIndexRunsAgainInANestedCall) {
  ExpectPrintedByIndexes(
      "    x = g(2);\n"
      "    $display(\"%0d\", calls);\n",
      "2\n");
}

TEST(ImplicitVariableSim, AnIncrementInAnIndexChangesItsVariableOnce) {
  ExpectPrintedByIndexes(
      "    i = 0; x = m[0][i++]; $display(\"%0d %0d\", x, i);\n"
      "    i = 0; x = m[i++][0]; $display(\"%0d %0d\", x, i);\n"
      "    i = 0; x = m[0][++i]; $display(\"%0d %0d\", x, i);\n"
      "    i = 2; x = m[0][--i]; $display(\"%0d %0d\", x, i);\n"
      "    i = 0; x = m[0][(i += 1)]; $display(\"%0d %0d\", x, i);\n"
      "    i = 0; x = m[0][(i = i + 1)]; $display(\"%0d %0d\", x, i);\n"
      "    i = 0; x = mem[i++][3:0]; $display(\"%0d %0d\", x, i);\n"
      "    i = 0; x = qq[i++][1]; $display(\"%0d %0d\", x, i);\n"
      "    i = 0; x = s[i++].n; $display(\"%0d %0d\", x, i);\n",
      "1 1\n1 1\n2 1\n2 1\n2 1\n2 1\n15 1\n2 1\n5 1\n");
}

}  // namespace
