#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(QueuePushBackSim, AClassPropertyWithFurtherDimensionsTakesWholeElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int a_t [2];\n"
                 "  typedef a_t b_t;\n"
                 "  class K;\n"
                 "    int qq [$][$];\n"
                 "    int cq [$][2];\n"
                 "    a_t tq [$];\n"
                 "    b_t bq [$];\n"
                 "    static int sq [$][2];\n"
                 "    rand bit [3:0] d [$][2];\n"
                 "    function new();\n"
                 "      d = '{'{1, 2}, '{3, 4}}; d.push_back('{5, 6});\n"
                 "    endfunction\n"
                 "    function int add();\n"
                 "      cq.push_back('{1, 2});\n"
                 "      return cq.size();\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  K k;\n"
                 "  int q1 [$];\n"
                 "  int n;\n"
                 "  initial begin\n"
                 "    k = new;\n"
                 "    q1.push_back(5); q1.push_back(6);\n"
                 "    k.qq.push_back(q1); k.qq[0].push_back(5);\n"
                 "    k.cq.push_back('{7, 8});\n"
                 "    k.tq.push_back('{1, 2}); k.bq.push_front('{3, 4});\n"
                 "    K::sq.push_back('{1, 9});\n"
                 "    $display(\"%0d %0d %0d %0d %0d\", k.qq.size(), "
                 "k.qq[0].size(), k.qq[0][2], k.cq.size(), k.cq[0][1]);\n"
                 "    $display(\"%0d %0d %0d %0d %0d\", k.tq.size(), "
                 "k.tq[0][1], k.bq[0][0], K::sq.size(), k.sq[0][1]);\n"
                 "    n = k.add();\n"
                 "    $display(\"%0d %p\", n, k.cq);\n"
                 "    $display(\"%0d %0d %0d\", k.d.size(), k.d[0][1], "
                 "k.d[2][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 3 5 1 8\n1 2 3 1 9\n2 '{'{7, 8}, '{1, 2}}\n3 2 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(QueuePushBackSim, AppendsElementAtEnd) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {10, 20};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(30);\n"
      "    result = q[0] * 10000 + q[1] * 100 + q[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 102030u);
}

TEST(QueuePushBackSim, IncreasesSizeByOne) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {20, 30};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(10);\n"
      "    result = q.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 3u);
}

TEST(QueuePushBackSim, OnEmptyQueueBecomesSoleElement) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(42);\n"
      "    result = q.size() * 1000 + q[0];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1042u);
}

TEST(QueuePushBackSim, MultiplePushesAccumulateAtEndInOrder) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(1);\n"
      "    q.push_back(2);\n"
      "    q.push_back(3);\n"
      "    result = q[0] * 100 + q[1] * 10 + q[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 123u);
}

TEST(QueuePushBackSim, InterleavedWithPushFrontOrdersBackVsFront) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(1);\n"
      "    q.push_back(2);\n"
      "    q.push_back(3);\n"
      "    q.push_front(9);\n"
      "    result = q[0] * 1000 + q[1] * 100 + q[2] * 10 + q[3];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 9123u);
}

TEST(QueuePushBackSim, AppendsFourStateElementAtEnd) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] q[$] = {8'h55};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(8'hAA);\n"
      "    result = q[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0xAAu);
}

TEST(QueuePushBackSim, AppendsStringElement) {
  auto v = RunAndGet(
      "module t;\n"
      "  string q[$] = {\"a\"};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(\"bee\");\n"
      "    result = (q[0] == \"a\" && q[1] == \"bee\") ? 7 : 0;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 7u);
}

TEST(QueuePushBackSim, AppendsRealElement) {
  auto v = RunAndGet(
      "module t;\n"
      "  real q[$] = {1.5};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(2.5);\n"
      "    result = (q[0] == 1.5 && q[1] == 2.5) ? 9 : 0;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 9u);
}

TEST(QueuePushBackSim, ItemFromRuntimeExpression) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {20};\n"
      "  int x = 3;\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(x + 4);\n"
      "    result = q[1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 7u);
}

TEST(QueuePushBackSim, OnProceduralAssignmentPatternQueue) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial begin\n"
      "    q = {100, 200};\n"
      "    q.push_back(50);\n"
      "    result = q[1] * 100 + q[2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20050u);
}

TEST(QueuePushBackSim, PushedValueRoundTripsThroughPopBack) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {20};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(9);\n"
      "    result = q.pop_back();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 9u);
}

TEST(QueuePushBackSim, ElementKeepsTheValueOfAStructPushed) {
  auto v = RunAndGet(
      "module t;\n"
      "  typedef struct { int a; int b; } s_t;\n"
      "  s_t q[$];\n"
      "  s_t e;\n"
      "  int result;\n"
      "  initial begin\n"
      "    e.a = 11; e.b = 22;\n"
      "    q.push_back(e);\n"
      "    e.a = 3;\n"
      "    q.insert(0, e);\n"
      "    e.a = 0;\n"
      "    result = q[1].a * 10000 + q[0].a * 100 + q[1].b;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 110322u);
}

TEST(QueuePushBackSim, PushesAnArrayVariableOntoAQueueOfArrays) {
  auto v = RunAndGet(
      "module t;\n"
      "  int r[$][3];\n"
      "  int a[3] = '{1, 2, 3};\n"
      "  int result;\n"
      "  initial begin\n"
      "    r.push_back('{4, 5, 6});\n"
      "    r.push_back(a);\n"
      "    a[1] = 9;\n"
      "    result = r.size() * 10000 + r[1][0] * 100 + r[1][1] * 10 +\n"
      "             r[1][2];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20123u);
}

TEST(QueuePushBackSim, AStructuresQueueOfStringsKeepsEachElementWhole) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { string q[$]; } s_t;\n"
                       "  class C;\n"
                       "    s_t s;\n"
                       "    function void fill();\n"
                       "      s.q.push_back(\"m\");\n"
                       "      s.q.push_back(\"nopqrstuvw\");\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  s_t m, a [2];\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    m.q.push_back(\"b\");\n"
                       "    m.q.push_back(\"abcdefghij\");\n"
                       "    m.q.push_back(\"\");\n"
                       "    $display(\"%0d [%s] [%s] [%s]\", m.q.size(), "
                       "m.q[0], m.q[1], m.q[2]);\n"
                       "    a[1].q.push_back(\"x\");\n"
                       "    a[1].q.push_back(\"klmnopqrst\");\n"
                       "    $display(\"%0d %0d [%s] [%s]\", a[0].q.size(), "
                       "a[1].q.size(), a[1].q[0],\n"
                       "             a[1].q[1]);\n"
                       "    c = new;\n"
                       "    c.fill();\n"
                       "    c.s.q.push_back(\"y\");\n"
                       "    $display(\"%0d [%s] [%s] [%s]\", c.s.q.size(), "
                       "c.s.q[0], c.s.q[1],\n"
                       "             c.s.q[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 [b] [abcdefghij] []\n"
            "0 2 [x] [klmnopqrst]\n"
            "3 [m] [nopqrstuvw] [y]\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace

TEST(QueuePushBackSim, AConcatenationOfElementsIsPushedOntoAQueueOfQueues) {
  auto v = RunAndGet(
      "module t;\n"
      "  int qq[$][$];\n"
      "  int m[3] = '{10, 20, 30};\n"
      "  int result;\n"
      "  initial begin\n"
      "    qq.push_back({5, m[1]});\n"
      "    result = qq.size() * 10000 + qq[0].size() * 1000 + qq[0][0] * 100 "
      "+\n"
      "             qq[0][1];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 12520u);
}
