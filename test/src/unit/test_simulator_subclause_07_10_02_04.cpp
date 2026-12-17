#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(QueuePopFrontSim, ReturnsFirstElement) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {10, 20, 30};\n"
      "  int result;\n"
      "  initial result = q.pop_front();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 10u);
}

TEST(QueuePopFrontSim, RemovesFrontLeavingRestInOrder) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {10, 20, 30};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.pop_front();\n"
      "    result = q[0];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(QueuePopFrontSim, ReducesSizeByOne) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {10, 20, 30};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.pop_front();\n"
      "    result = q.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 2u);
}

TEST(QueuePopFrontSim, RepeatedCallsDrainFrontToBack) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {1, 2, 3};\n"
      "  int a, b, c, result;\n"
      "  initial begin\n"
      "    a = q.pop_front();\n"
      "    b = q.pop_front();\n"
      "    c = q.pop_front();\n"
      "    result = a * 100 + b * 10 + c;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 123u);
}

TEST(QueuePopFrontSim, ResultUsableAsExpressionOperand) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {5, 9};\n"
      "  int result;\n"
      "  initial result = q.pop_front() + 100;\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 105u);
}

TEST(QueuePopFrontSim, FrontIsOldestPushBack) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(41);\n"
      "    q.push_back(42);\n"
      "    result = q.pop_front();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 41u);
}

TEST(QueuePopFrontSim, FrontOfProceduralAssignmentPattern) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial begin\n"
      "    q = {100, 200, 300};\n"
      "    result = q.pop_front();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 100u);
}

TEST(QueuePopFrontSim, SingleElementLeavesQueueEmpty) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {42};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.pop_front();\n"
      "    result = q.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(QueuePopFrontSim, EmptyFourStateLogicQueueReturnsX) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] q[$];\n"
      "  int result;\n"
      "  initial result = $isunknown(q.pop_front());\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1u);
}

TEST(QueuePopFrontSim, EmptyTwoStateIntQueueReturnsZero) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial result = q.pop_front();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(QueuePopFrontSim, EmptyTwoStateIntQueueHasNoUnknownBits) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial result = $isunknown(q.pop_front());\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(QueuePopFrontSim, DrainedFourStateQueueThenPopReturnsX) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] q[$];\n"
      "  logic [7:0] first;\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(8'h55);\n"
      "    first = q.pop_front();\n"
      "    result = $isunknown(q.pop_front());\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1u);
}

TEST(QueuePopFrontSim, EmptyQueuePopLeavesQueueEmpty) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.pop_front();\n"
      "    result = q.size();\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(QueuePopFrontSim, PopOnEmptyDoesNotDisturbLaterPush) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$] = {3};\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.pop_front();\n"
      "    q.pop_front();\n"
      "    q.push_back(77);\n"
      "    result = q.size() * 1000 + q[0];\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1077u);
}

TEST(QueuePopFrontSim, ReturnsSignedForASignedElementType) {
  auto v = RunAndGet(
      "module t;\n"
      "  int q[$];\n"
      "  bit [31:0] u;\n"
      "  int result;\n"
      "  initial begin\n"
      "    u = 32'hDEADBEEF;\n"
      "    q.push_back(u);\n"
      "    result = q.pop_front() < 0;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 1u);
}

TEST(QueuePopFrontSim, ReturnsUnsignedForAnUnsignedElementType) {
  auto v = RunAndGet(
      "module t;\n"
      "  bit [31:0] q[$];\n"
      "  int result;\n"
      "  initial begin\n"
      "    q.push_back(-5);\n"
      "    result = q.pop_front() < 0;\n"
      "  end\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(QueuePopFrontSim, AnArrayElementGoesWholeToEachKindOfTarget) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  typedef int a_t [2];\n"
          "  a_t pq [$];\n"
          "endpackage\n"
          "module t;\n"
          "  typedef int a_t [2];\n"
          "  typedef int d_t [3:1];\n"
          "  int q [$][2];\n"
          "  a_t aq [$];\n"
          "  a_t dd [];\n"
          "  d_t dq [$];\n"
          "  int r [2], b [4], rd [3:1], dy [], dc [], rq [$];\n"
          "  initial begin\n"
          "    q = '{'{1, 2}, '{3, 4}, '{5, 6}, '{7, 8}, '{9, 10}, "
          "'{11, 12}, '{13, 14}};\n"
          "    r = q.pop_front();\n"
          "    dy = q.pop_front();\n"
          "    rq = q.pop_front();\n"
          "    b[1:2] = q.pop_front();\n"
          "    dd = new[2];\n"
          "    dd[1] = q.pop_front();\n"
          "    aq.push_back(q.pop_front());\n"
          "    dc = {q.pop_front(), 0};\n"
          "    dq.push_back('{1, 2, 3});\n"
          "    rd = dq.pop_front();\n"
          "    p::pq.push_back(r);\n"
          "    dd[0] = p::pq.pop_front();\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", r[1], dy.size(), "
          "dy[1], rq.size(), rq[0], b[1], b[3]);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", dd[1][0], dd[1][1], "
          "aq[0][1], dc.size(), dc[1], dc[2]);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", rd[3], rd[1], dd[0][1], "
          "q.size(), dq.size(), p::pq.size());\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 2 4 2 5 7 0\n9 10 12 3 14 0\n1 3 2 0 0 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(QueuePopFrontSim, AnEmptyQueueOfArraysGivesTheDefaultOfEachElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int q [$][2];\n"
                       "  logic [3:0] lq [$][2];\n"
                       "  int r [2] = '{7, 7};\n"
                       "  logic [3:0] lr [2] = '{4'h5, 4'h5};\n"
                       "  initial begin\n"
                       "    r = q.pop_front();\n"
                       "    lr = lq.pop_front();\n"
                       "    $display(\"%0d %0d %b %b %0d %0d\", r[0], r[1], "
                       "lr[0], lr[1], q.size(), lq.size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0 xxxx xxxx 0 0\n");
}

TEST(QueuePopFrontSim, APopOfAnArrayElementRemovesItOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int q [$][2];\n"
                       "  int r [2];\n"
                       "  initial begin\n"
                       "    q = '{'{1, 2}, '{3, 4}, '{5, 6}};\n"
                       "    void'(q.pop_front());\n"
                       "    r <= q.pop_front();\n"
                       "    $display(\"%0d %0d\", q.size(), q[0][1]);\n"
                       "    #1 $display(\"%0d %0d\", r[0], r[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 6\n3 4\n");
}

TEST(QueuePopFrontSim, APopThroughACallResultTakesTheArrayOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class K;\n"
                       "  int qa [$][2] = '{'{4, 5}, '{6, 7}};\n"
                       "endclass\n"
                       "module t;\n"
                       "  K k = new;\n"
                       "  int calls;\n"
                       "  int r [2];\n"
                       "  function K pk(); calls++; return k; endfunction\n"
                       "  initial begin\n"
                       "    r = pk().qa.pop_front();\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", calls, r[0], "
                       "r[1], k.qa.size(), k.qa[0][1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 4 5 1 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
