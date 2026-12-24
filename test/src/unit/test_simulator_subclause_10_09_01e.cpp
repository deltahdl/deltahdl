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

}  // namespace
