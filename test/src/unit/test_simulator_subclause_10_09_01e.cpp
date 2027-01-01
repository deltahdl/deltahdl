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

TEST(IndexKeysToQueue, EachKeyGivesTheElementItNames) {
  ExpectPrinted(
      "module t;\n"
      "  localparam int L = 2;\n"
      "  int q [$] = '{9, 9, 9, 9};\n"
      "  int d [];\n"
      "  initial begin\n"
      "    q = '{0: 5, 1: 6};\n"
      "    $display(\"%0d %0d %0d\", q.size(), q[0], q[1]);\n"
      "    q = '{L: 4, 0: 8, 1: q[1]};\n"
      "    $display(\"%0d %0d %0d %0d\", q.size(), q[0], q[1], q[2]);\n"
      "    d = '{1: 6, L + 1: 3, 0: 5, L: 7};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", d.size(), d[0], d[1], d[2], "
      "d[3]);\n"
      "    d = '{0: 2};\n"
      "    $display(\"%0d %0d\", d.size(), d[0]);\n"
      "    q <= '{1: 12, 0: 11};\n"
      "    d <= '{2: 23, 1: 22, 0: 21};\n"
      "    $display(\"%0d %0d\", q.size(), d.size());\n"
      "    #1 $display(\"%0d %0d %0d\", q.size(), q[0], q[1]);\n"
      "    $display(\"%0d %0d %0d %0d\", d.size(), d[0], d[1], d[2]);\n"
      "  end\n"
      "endmodule\n",
      "2 5 6\n3 8 6 4\n4 5 6 7 3\n1 2\n3 1\n2 11 12\n3 21 22 23\n");
}

TEST(IndexKeysToQueue, ADeclarationTakesOneElementForEachKey) {
  ExpectPrinted(
      "package pk;\n"
      "  int pq [$] = '{1: 12, 0: 11};\n"
      "  int pd [] = '{2: 15, 1: 14, 0: 13};\n"
      "endpackage\n"
      "module t;\n"
      "  int q [$] = '{1: 22, 0: 21};\n"
      "  int d [] = '{0: 23, 2: 25, 1: 24};\n"
      "  task automatic show(int n);\n"
      "    int tq [$] = '{1: n + 1, 0: n};\n"
      "    int td [] = '{1: n + 3, 0: n + 2, 2: n + 4};\n"
      "    $display(\"%0d %0d %0d\", tq.size(), tq[0], tq[1]);\n"
      "    $display(\"%0d %0d %0d %0d\", td.size(), td[0], td[1], td[2]);\n"
      "  endtask\n"
      "  initial begin\n"
      "    static int bq [$] = '{1: 42, 0: 41};\n"
      "    $display(\"%0d %0d %0d\", pk::pq.size(), pk::pq[0], pk::pq[1]);\n"
      "    $display(\"%0d %0d %0d %0d\", pk::pd.size(), pk::pd[0], pk::pd[1],\n"
      "             pk::pd[2]);\n"
      "    $display(\"%0d %0d %0d\", q.size(), q[0], q[1]);\n"
      "    $display(\"%0d %0d %0d %0d\", d.size(), d[0], d[1], d[2]);\n"
      "    show(31);\n"
      "    $display(\"%0d %0d %0d\", bq.size(), bq[0], bq[1]);\n"
      "  end\n"
      "endmodule\n",
      "2 11 12\n3 13 14 15\n2 21 22\n3 23 24 25\n2 31 32\n3 33 34 35\n"
      "2 41 42\n");
}

TEST(IndexKeysToQueue, AClassPropertyTakesOneElementForEachKey) {
  ExpectPrinted(
      "class C;\n"
      "  int q [$] = '{1: 12, 0: 11};\n"
      "  int d [] = '{2: 15, 0: 13, 1: 14};\n"
      "  static int sd [] = '{1: 17, 0: 16};\n"
      "  int m [][2];\n"
      "  function void put();\n"
      "    q = '{2: 23, 0: 21, 1: 22};\n"
      "    d = '{1: 25, 0: 24};\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C h = new;\n"
      "  initial begin\n"
      "    $display(\"%0d %0d %0d\", h.q.size(), h.q[0], h.q[1]);\n"
      "    $display(\"%0d %0d %0d %0d\", h.d.size(), h.d[0], h.d[1], "
      "h.d[2]);\n"
      "    $display(\"%0d %0d %0d\", C::sd.size(), C::sd[0], C::sd[1]);\n"
      "    h.put();\n"
      "    $display(\"%0d %0d %0d %0d\", h.q.size(), h.q[0], h.q[1], "
      "h.q[2]);\n"
      "    $display(\"%0d %0d %0d\", h.d.size(), h.d[0], h.d[1]);\n"
      "    h.d = '{3: 34, 1: 32, 2: 33, 0: 31};\n"
      "    $display(\"%0d %0d %0d\", h.d.size(), h.d[0], h.d[3]);\n"
      "    h.q = '{1: 36, 0: 35};\n"
      "    $display(\"%0d %0d %0d\", h.q.size(), h.q[0], h.q[1]);\n"
      "    h.m = '{1: '{43, 44}, 0: '{1: 42, 0: 41}};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", h.m.size(), h.m[0][0], "
      "h.m[0][1],\n"
      "             h.m[1][0], h.m[1][1]);\n"
      "  end\n"
      "endmodule\n",
      "2 11 12\n3 13 14 15\n2 16 17\n3 21 22 23\n2 24 25\n4 31 34\n"
      "2 35 36\n2 41 42 43 44\n");
}

TEST(IndexKeysToQueue, AParameterTakesOneElementForEachKey) {
  ExpectPrinted(
      "package pk;\n"
      "  parameter int D [] = '{1: 12, 0: 11};\n"
      "endpackage\n"
      "class C;\n"
      "  parameter int D [] = '{2: 23, 1: 22, 0: 21};\n"
      "  parameter int Q [$] = '{0: 24, 1: 25};\n"
      "  static function void show();\n"
      "    $display(\"%0d %0d %0d %0d\", D.size(), D[0], D[1], D[2]);\n"
      "    $display(\"%0d %0d %0d\", Q.size(), Q[0], Q[1]);\n"
      "  endfunction\n"
      "endclass\n"
      "module sub #(parameter int Q [$] = '{9});\n"
      "  initial #1 $display(\"%0d %0d %0d\", Q.size(), Q[0], Q[1]);\n"
      "endmodule\n"
      "module t;\n"
      "  parameter int Q [$] = '{1: 32, 0: 31};\n"
      "  sub #(.Q('{1: 42, 0: 41})) u ();\n"
      "  initial begin\n"
      "    $display(\"%0d %0d %0d\", pk::D.size(), pk::D[0], pk::D[1]);\n"
      "    C::show();\n"
      "    $display(\"%0d %0d %0d\", Q.size(), Q[0], Q[1]);\n"
      "  end\n"
      "endmodule\n",
      "2 11 12\n3 21 22 23\n2 24 25\n2 31 32\n2 41 42\n");
}

TEST(IndexKeysToQueue, ATypedPatternOfAQueueHasOneElementForEachKey) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int iq_t [$];\n"
      "  typedef int id_t [];\n"
      "  int q [$], e [$];\n"
      "  int d [];\n"
      "  iq_t k = iq_t'{1: 2, 0: 1};\n"
      "  initial begin\n"
      "    $display(\"%0d %0d %0d\", k.size(), k[0], k[1]);\n"
      "    q = iq_t'{1: 6, 0: 5};\n"
      "    $display(\"%0d %0d %0d\", q.size(), q[0], q[1]);\n"
      "    d = id_t'{0: 7, 2: 9, 1: 8};\n"
      "    $display(\"%0d %0d %0d %0d\", d.size(), d[0], d[1], d[2]);\n"
      "    e = {4, iq_t'{1: 6, 0: 5}, 3};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", e.size(), e[0], e[1], e[2], "
      "e[3]);\n"
      "    $display(\"%0d %0d\", q == iq_t'{1: 6, 0: 5}, "
      "q == iq_t'{0: 6, 1: 5});\n"
      "  end\n"
      "endmodule\n",
      "2 1 2\n2 5 6\n3 7 8 9\n4 4 5 6 3\n1 0\n");
}

TEST(IndexKeysToQueue, ATypedPatternOfAFixedSizeArrayKeepsItsOwnElements) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int a3_t [3];\n"
      "  typedef int down_t [2:0];\n"
      "  typedef int two_t [2][2];\n"
      "  int q [$];\n"
      "  int d [];\n"
      "  int m [$][2];\n"
      "  int f [3] = '{1, 1, 3};\n"
      "  initial begin\n"
      "    q = a3_t'{default: 4};\n"
      "    $display(\"%0d %0d %0d\", q.size(), q[0], q[2]);\n"
      "    d = down_t'{0: 8, 1: 7, 2: 6};\n"
      "    $display(\"%0d %0d %0d %0d\", d.size(), d[0], d[1], d[2]);\n"
      "    d = a3_t'{1: 5, int: 2};\n"
      "    $display(\"%0d %0d %0d %0d\", d.size(), d[0], d[1], d[2]);\n"
      "    m = two_t'{1: '{3, 4}, 0: '{1, 2}};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", m.size(), m[0][0], m[0][1],\n"
      "             m[1][0], m[1][1]);\n"
      "    $display(\"%0d %0d\", f == a3_t'{2: 3, default: 1},\n"
      "             a3_t'{2: 1, default: 3} == f);\n"
      "  end\n"
      "endmodule\n",
      "3 4 4\n3 6 7 8\n3 2 5 2\n2 1 2 3 4\n1 0\n");
}

TEST(IndexKeysToQueue, AnArgumentAndAReturnTakeOneElementForEachKey) {
  ExpectPrinted(
      "module t;\n"
      "  typedef int iq_t [$];\n"
      "  int r [$];\n"
      "  function automatic int packed_sum(int q [$], int d []);\n"
      "    return q.size() * 1000 + d.size() * 100 + q[0] * 10 + d[1];\n"
      "  endfunction\n"
      "  function automatic iq_t made(int n);\n"
      "    return '{1: n + 1, 0: n};\n"
      "  endfunction\n"
      "  initial begin\n"
      "    $display(\"%0d\", packed_sum('{1: 6, 0: 5}, '{2: 9, 1: 8, 0: 7}));\n"
      "    r = made(3);\n"
      "    $display(\"%0d %0d %0d\", r.size(), r[0], r[1]);\n"
      "  end\n"
      "endmodule\n",
      "2358\n2 3 4\n");
}

TEST(IndexKeysToQueue, KeysOrderTheRowsAndTheElementsOfARow) {
  ExpectPrinted(
      "module t;\n"
      "  int qq [$][$] = '{1: '{2, 3}, 0: '{1}};\n"
      "  int dq [][$];\n"
      "  int qf [$][2];\n"
      "  initial begin\n"
      "    $display(\"%0d %0d %0d %0d\", qq.size(), qq[0].size(), "
      "qq[0][0],\n"
      "             qq[1][1]);\n"
      "    qq = '{0: '{1: 5, 0: 4}, 1: '{2: 8, 0: 6, 1: 7}};\n"
      "    $display(\"%0d %0d %0d %0d\", qq.size(), qq[0].size(), "
      "qq[0][0],\n"
      "             qq[0][1]);\n"
      "    $display(\"%0d %0d %0d %0d\", qq[1].size(), qq[1][0], qq[1][1],\n"
      "             qq[1][2]);\n"
      "    dq = '{2: '{9}, 0: '{1: 2, 0: 1}, 1: '{5, 6, 7}};\n"
      "    $display(\"%0d %0d %0d %0d\", dq.size(), dq[0][1], "
      "dq[1].size(),\n"
      "             dq[2][0]);\n"
      "    qf = '{1: '{1: 14, 0: 13}, 0: '{11, 12}};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", qf.size(), qf[0][0], "
      "qf[0][1],\n"
      "             qf[1][0], qf[1][1]);\n"
      "    qq.push_back('{1: 22, 0: 21});\n"
      "    $display(\"%0d %0d %0d\", qq[2].size(), qq[2][0], qq[2][1]);\n"
      "  end\n"
      "endmodule\n",
      "2 1 1 3\n2 2 4 5\n3 6 7 8\n3 2 3 9\n2 11 12 13 14\n2 21 22\n");
}

TEST(IndexKeysToQueue, ElementsOfEachTypeKeepTheirValues) {
  ExpectPrinted(
      "module t;\n"
      "  class C;\n"
      "    int v;\n"
      "    function new(int n); v = n; endfunction\n"
      "  endclass\n"
      "  typedef struct { byte a; int b; } s_t;\n"
      "  string s [$];\n"
      "  real r [];\n"
      "  logic [3:0] l [$];\n"
      "  s_t x = '{1, 2}, y = '{3, 4};\n"
      "  s_t p [$];\n"
      "  C a = new(7), b = new(8);\n"
      "  C h [];\n"
      "  initial begin\n"
      "    s = '{1: \"longer than eight\", 0: \"b\"};\n"
      "    $display(\"%0d %s %s\", s.size(), s[0], s[1]);\n"
      "    r = '{1: 2.5, 0: 1};\n"
      "    $display(\"%0d %0.1f %0.1f\", r.size(), r[0], r[1]);\n"
      "    l = '{1: 4'b1x0z, 0: 20};\n"
      "    $display(\"%0d %b %b\", l.size(), l[0], l[1]);\n"
      "    p = '{1: x, 0: y};\n"
      "    $display(\"%0d %0d %0d %0d %0d\", p.size(), p[0].a, p[0].b, "
      "p[1].a,\n"
      "             p[1].b);\n"
      "    h = '{1: a, 0: b, 2: null};\n"
      "    $display(\"%0d %0d %0d %0d\", h.size(), h[0].v, h[1].v, h[2] == "
      "null);\n"
      "  end\n"
      "endmodule\n",
      "2 b longer than eight\n2 1.0 2.5\n2 0100 1x0z\n2 3 4 1 2\n"
      "3 8 7 1\n");
}

TEST(IndexKeysToQueue, ABoundedQueueDropsTheElementsPastItsBound) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int q [$:1];\n"
                       "  initial begin\n"
                       "    q = '{1: 6, 0: 5};\n"
                       "    $display(\"%0d %0d %0d\", q.size(), q[0], q[1]);\n"
                       "    q = '{2: 9, 1: 8, 0: 7};\n"
                       "    $display(\"%0d %0d %0d\", q.size(), q[0], q[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 5 6\n2 7 8\n");
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "bounded queue overflow in assignment", 6,
                              "7.10.5"));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TypeKeyOfAnInstance, AModulesTypedefHasTheBoundsItsInstanceGivesIt) {
  ExpectPrinted(
      "module m #(parameter W = 8);\n"
      "  localparam int L = 8;\n"
      "  typedef logic [W-1:0] w_t;\n"
      "  typedef logic [L-1:0] l_t;\n"
      "  typedef struct { logic [7:0] a; int b; } s_t;\n"
      "  typedef struct { s_t in; logic [7:0] c; } n_t;\n"
      "  s_t s, r, sa [2];\n"
      "  n_t n;\n"
      "  logic [7:0] a [2], b [2], md [2][2];\n"
      "  initial begin\n"
      "    s = '{w_t: 5, default: 0};\n"
      "    r = '{l_t: 6, default: 0};\n"
      "    a = '{w_t: 9, default: 1};\n"
      "    b = '{l_t: 4, default: 1};\n"
      "    md = '{w_t: 3, default: 2};\n"
      "    n = '{w_t: 7, default: 2};\n"
      "    sa = '{w_t: 7, default: 2};\n"
      "    #W $display(\"%0d: %0d %0d, %0d %0d\", W, s.a, s.b, r.a, r.b);\n"
      "    $display(\"%0d %0d, %0d %0d\", a[0], a[1], b[0], b[1]);\n"
      "    $display(\"%0d %0d %0d %0d\", md[0][0], md[0][1], md[1][0],\n"
      "             md[1][1]);\n"
      "    $display(\"%0d %0d %0d, %0d %0d %0d %0d\", n.in.a, n.in.b, n.c,\n"
      "             sa[0].a, sa[0].b, sa[1].a, sa[1].b);\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  m wide();\n"
      "  m #(.W(4)) narrow();\n"
      "endmodule\n",
      "4: 0 0, 6 0\n1 1, 4 4\n2 2 2 2\n2 2 2, 2 2 2 2\n"
      "8: 5 0, 6 0\n9 9, 4 4\n3 3 3 3\n7 2 7, 7 2 7 2\n");
}

TEST(TypeKeyOfAnInstance, AConstantsPatternReadsTheTypesOfItsInstance) {
  ExpectPrinted(
      "module m #(parameter W = 8, parameter type T = logic [W-1:0]);\n"
      "  typedef logic [W-1:0] w_t;\n"
      "  typedef struct { logic [7:0] a; int b; } s_t;\n"
      "  localparam s_t S = '{w_t: 9, default: 1};\n"
      "  localparam s_t R = '{T: 5, default: 2};\n"
      "  localparam logic [7:0] A [2] = '{w_t: 7, default: 3};\n"
      "  if (1) begin : g\n"
      "    typedef logic [W-1:0] g_t;\n"
      "    localparam s_t S = '{w_t: 6, default: 4};\n"
      "    localparam logic [7:0] A [2] = '{g_t: 8, default: 5};\n"
      "    initial #(W + 1) $display(\"g %0d %0d, %0d %0d\", S.a, S.b,\n"
      "                              A[0], A[1]);\n"
      "  end\n"
      "  initial #W $display(\"%0d: %0d %0d, %0d %0d, %0d %0d\", W, S.a, S.b,\n"
      "                      R.a, R.b, A[0], A[1]);\n"
      "endmodule\n"
      "module t #(parameter W = 8);\n"
      "  typedef logic [W-1:0] w_t;\n"
      "  parameter logic [7:0] A [2] = '{w_t: 7, default: 3};\n"
      "  m wide();\n"
      "  m #(.W(4)) narrow();\n"
      "  initial $display(\"t %0d %0d\", A[0], A[1]);\n"
      "endmodule\n",
      "t 7 7\n4: 1 1, 2 2, 3 3\ng 4 4, 5 5\n"
      "8: 9 1, 5 2, 7 7\ng 6 4, 8 8\n");
}

TEST(TypeKeyOfAnInstance, AGenerateBlocksTypedefHasTheBoundsOfItsBlock) {
  ExpectPrinted(
      "module t #(parameter W = 8);\n"
      "  typedef logic [3:0] n_t;\n"
      "  for (genvar i = 4; i <= 8; i += 4) begin : g\n"
      "    localparam int K = 12 - i;\n"
      "    typedef logic [i-1:0] i_t;\n"
      "    typedef logic [K-1:0] k_t;\n"
      "    typedef logic [W-1:0] w_t;\n"
      "    typedef logic [W-1:0] n_t;\n"
      "    logic [7:0] a [2], b [2], c [2], d [2];\n"
      "    initial begin\n"
      "      a = '{i_t: 9, default: 1};\n"
      "      b = '{k_t: 9, default: 1};\n"
      "      c = '{w_t: 9, default: 1};\n"
      "      d = '{n_t: 9, default: 1};\n"
      "      #i $display(\"%0d: %0d %0d %0d %0d\", i, a[0], b[1], c[0], "
      "d[1]);\n"
      "    end\n"
      "  end\n"
      "  logic [7:0] e [2];\n"
      "  initial begin\n"
      "    e = '{n_t: 9, default: 1};\n"
      "    #9 $display(\"%0d\", e[0]);\n"
      "  end\n"
      "endmodule\n",
      "4: 1 9 9 9\n8: 9 1 9 9\n1\n");
}

TEST(TypeKeyOfAnInstance, ABlockInsideAnotherReadsTheTypesAroundIt) {
  ExpectPrinted(
      "module t;\n"
      "  for (genvar i = 4; i <= 8; i += 4) begin : g\n"
      "    localparam type T = logic [i-1:0];\n"
      "    typedef logic [i-1:0] i_t;\n"
      "    typedef logic [i-1:0] n_t;\n"
      "    if (1) begin : h\n"
      "      typedef logic [11-i:0] n_t;\n"
      "      localparam logic [7:0] P [2] = '{i_t: 9, default: 1};\n"
      "      logic [7:0] v [2] = '{i_t: 9, default: 1};\n"
      "      logic [7:0] w [2], a [2], b [2], c [2];\n"
      "      assign w = '{i_t: 9, default: 1};\n"
      "      initial begin\n"
      "        a = '{i_t: 9, default: 1};\n"
      "        b = '{T: 9, default: 1};\n"
      "        c = '{n_t: 9, default: 1};\n"
      "        #i $display(\"%0d: %0d %0d %0d %0d %0d %0d\", i, P[0], v[1],\n"
      "                    w[0], a[1], b[0], c[1]);\n"
      "      end\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      "4: 1 1 1 1 1 9\n8: 9 9 9 9 9 1\n");
}

TEST(TypeKeyOfAnInstance, AModulesFunctionReadsNoTypeOfTheBlockThatCallsIt) {
  ExpectPrinted(
      "module t #(parameter W = 8);\n"
      "  typedef logic [W-1:0] w_t;\n"
      "  function automatic logic [7:0] outer();\n"
      "    logic [7:0] r [2];\n"
      "    r = '{w_t: 9, default: 1};\n"
      "    return r[1];\n"
      "  endfunction\n"
      "  if (1) begin : g\n"
      "    typedef logic [W-5:0] w_t;\n"
      "    function automatic logic [7:0] own();\n"
      "      logic [7:0] r [2];\n"
      "      r = '{w_t: 9, default: 1};\n"
      "      return r[1];\n"
      "    endfunction\n"
      "    logic [7:0] v = outer(), u = own();\n"
      "    if (1) begin : h\n"
      "      typedef logic [W-1:0] w_t;\n"
      "      logic [7:0] n = own();\n"
      "      initial #1 $display(\"%0d %0d %0d\", outer(), own(), n);\n"
      "    end\n"
      "    initial $display(\"%0d %0d %0d %0d\", outer(), own(), v, u);\n"
      "  end\n"
      "endmodule\n",
      "9 1 9 1\n9 1 1\n");
}

TEST(TypeKeyOfAnInstance, ABlockReadsItsOwnTypeOnlyBelowItsDeclaration) {
  ExpectPrinted(
      "module t;\n"
      "  typedef logic [2:0] n_t;\n"
      "  if (1) begin : g\n"
      "    localparam logic [7:0] P [2] = '{n_t: 9, default: 1};\n"
      "    logic [7:0] v [2], n [2], w [2], m [2];\n"
      "    function automatic int above();\n"
      "      n_t l;\n"
      "      l = 8'hff;\n"
      "      return l;\n"
      "    endfunction\n"
      "    if (1) begin : h\n"
      "      initial n = '{n_t: 9, default: 1};\n"
      "    end\n"
      "    initial begin\n"
      "      v = '{n_t: 9, default: 1};\n"
      "      #1 $display(\"%h %0d %0d %0d %0d\", n_t'(8'hff), P[0], v[0],\n"
      "                  n[0], above());\n"
      "    end\n"
      "    typedef logic [7:0] n_t;\n"
      "    localparam logic [7:0] Q [2] = '{n_t: 9, default: 1};\n"
      "    function automatic int below();\n"
      "      n_t l;\n"
      "      l = 8'hff;\n"
      "      return l;\n"
      "    endfunction\n"
      "    if (1) begin : k\n"
      "      initial m = '{n_t: 9, default: 1};\n"
      "    end\n"
      "    initial begin\n"
      "      w = '{n_t: 9, default: 1};\n"
      "      #2 $display(\"%h %0d %0d %0d %0d\", n_t'(8'hff), Q[0], w[0],\n"
      "                  m[0], below());\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      "7 1 1 1 7\nff 9 9 9 255\n");
}

TEST(TypeKeyOfAnInstance, AnOverrideReadsTheNamesOfTheBlockThatGivesIt) {
  ExpectPrinted(
      "module c #(parameter int D = 0,\n"
      "           parameter logic [7:0] A [2] = '{0, 0});\n"
      "  initial #D $display(\"%0d: %0d %0d\", D, A[0], A[1]);\n"
      "endmodule\n"
      "module t;\n"
      "  typedef logic [3:0] w_t;\n"
      "  localparam int K = 99;\n"
      "  for (genvar i = 4; i <= 8; i += 4) begin : g\n"
      "    localparam int K = i + 1;\n"
      "    typedef logic [i-1:0] w_t;\n"
      "    c #(i, '{w_t: 9, default: 1}) by_type();\n"
      "    c #(i + 1, '{K, 2}) by_value();\n"
      "    c #(i + 2) by_defparam();\n"
      "    defparam by_defparam.A = '{w_t: 7, default: K};\n"
      "    if (1) begin : h\n"
      "      c #(i + 3, '{w_t: 6, default: K}) inner();\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      "4: 1 1\n5: 5 2\n6: 5 5\n7: 5 5\n"
      "8: 9 9\n9: 9 2\n10: 7 7\n11: 6 6\n");
}

TEST(TypeKeyOfAScopeSim, AFunctionReadsTheNamesOfTheBlockThatDeclaresIt) {
  ExpectPrinted(R"(module t;
  if (1) begin : g
    localparam int K = 3;
    typedef logic [7:0] n_t;
    function automatic logic [7:0] f(); logic [7:0] r [2]; r = '{n_t: 9,
      default: 1}; return r[1] + K; endfunction
    if (1) begin : h
      localparam int K = 50;
      typedef logic [3:0] n_t;
      logic [7:0] v = f();
      logic [7:0] w;
      initial begin w = f(); $display("%0d %0d", v, w); end
    end
  end
endmodule
)",
                "12 12\n");
}

TEST(TypeKeyOfAScopeSim, DISABLED_AClassPropertysPatternReadsItsKeys) {
  ExpectPrinted(R"(module t;
  typedef logic [7:0] f_t;
  class C; int ci [2]; logic [7:0] ca [2];
    static logic [7:0] cs [2] = '{f_t: 9, default: 1};
    function void set(); ci = '{int: 9, default: 1}; ca = '{f_t: 9,
      default: 1}; endfunction endclass
  C c;
  initial begin
    c = new; c.set();
    $display("%0d %0d %0d", c.ci[1], c.ca[1], C::cs[1]);
  end
endmodule
)",
                "9 9 9\n");
}

}  // namespace
