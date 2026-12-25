#include <gtest/gtest.h>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ShallowCopySim, AForeachOverTheBitsOfACopiedArraysElementWalksItsRange) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  logic [2:1] q [$];\n"
          "  logic [1:2] d [];\n"
          "  logic [2:1] qq [$][$];\n"
          "  logic [2:1] fq [$][1:2];\n"
          "endclass\n"
          "module t;\n"
          "  C a = new;\n"
          "  C b;\n"
          "  initial begin\n"
          "    a.q.push_back(2'b01);\n"
          "    a.d = new[1];\n"
          "    a.d[0] = 2'b10;\n"
          "    a.qq.push_back('{2'b10});\n"
          "    a.fq.push_back('{2'b10, 2'b01});\n"
          "    b = new a;\n"
          "    foreach (b.q[i, k]) $write(\"%0d%0d:%b \", i, k, b.q[i][k]);\n"
          "    foreach (b.d[i, k]) $write(\"%0d%0d:%b \", i, k, b.d[i][k]);\n"
          "    $display;\n"
          "    foreach (b.qq[i, j, k])\n"
          "      $write(\"%0d%0d%0d:%b \", i, j, k, b.qq[i][j][k]);\n"
          "    foreach (b.fq[i, j, k])\n"
          "      $write(\"%0d%0d%0d:%b \", i, j, k, b.fq[i][j][k]);\n"
          "    $display;\n"
          "  end\n"
          "endmodule\n",
          f),
      "02:0 01:1 01:1 02:0 \n"
      "002:1 001:0 012:1 011:0 022:0 021:1 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ShallowCopySim, ASelectOfACopiedArraysElementNamesItsDeclaredBits) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  logic [2:1] q [$];\n"
                       "  logic [1:2] d [];\n"
                       "  logic [2:1] qq [$][$];\n"
                       "  logic [2:1] fq [$][1:2];\n"
                       "endclass\n"
                       "module t;\n"
                       "  C a = new;\n"
                       "  C b;\n"
                       "  initial begin\n"
                       "    a.q.push_back(2'b01);\n"
                       "    a.d = new[1];\n"
                       "    a.d[0] = 2'b10;\n"
                       "    a.qq.push_back('{2'b10});\n"
                       "    a.fq.push_back('{2'b10, 2'b01});\n"
                       "    b = new a;\n"
                       "    $display(\"%b %b %b %b %b\", b.q[0][1], "
                       "b.q[0][2:1], b.d[0][2],\n"
                       "             b.qq[0][0][2], b.fq[0][1][2]);\n"
                       "    b.q[0][2] = 1'b1;\n"
                       "    b.d[0][2] = 1'b1;\n"
                       "    b.qq[0][0][1] = 1'b1;\n"
                       "    b.fq[0][2][2] = 1'b1;\n"
                       "    $display(\"%b %b %b %b\", b.q[0], b.d[0], "
                       "b.qq[0][0], b.fq[0][2]);\n"
                       "    $display(\"%b %b %b %b\", a.q[0], a.d[0], "
                       "a.qq[0][0], a.fq[0][2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 01 0 1 1\n11 11 11 11\n01 10 10 01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ShallowCopySim, APartOfACopiedArraysElementIsWrittenInItsDeclaredBits) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  logic [4:1] q [$];\n"
                 "  logic [1:4] d [];\n"
                 "  logic [4:1] qq [$][$];\n"
                 "  logic [4:1] fq [$][1:2];\n"
                 "endclass\n"
                 "module t;\n"
                 "  C a = new;\n"
                 "  C b;\n"
                 "  initial begin\n"
                 "    a.q.push_back(4'h0);\n"
                 "    a.d = new[1];\n"
                 "    a.d[0] = 4'h0;\n"
                 "    a.qq.push_back('{4'h0});\n"
                 "    a.fq.push_back('{4'h0, 4'h0});\n"
                 "    b = new a;\n"
                 "    b.q[0][4:3] = 2'b10;\n"
                 "    b.d[0][1:2] = 2'b01;\n"
                 "    b.qq[0][0][2-:2] = 2'b11;\n"
                 "    b.fq[0][2][3+:2] = 2'b11;\n"
                 "    $display(\"%b %b %b %b\", b.q[0], b.d[0], b.qq[0][0], "
                 "b.fq[0][2]);\n"
                 "    $display(\"%b %b %b %b\", a.q[0], a.d[0], a.qq[0][0], "
                 "a.fq[0][2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1000 0100 0011 1100\n0000 0000 0000 0000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ShallowCopySim, ACopiedDynamicArrayOfEventsNamesTheSameEvents) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  event e [];\n"
                 "endclass\n"
                 "module t;\n"
                 "  C a = new;\n"
                 "  C b;\n"
                 "  initial begin\n"
                 "    a.e = new[2];\n"
                 "    b = new a;\n"
                 "    fork\n"
                 "      begin @(a.e[0]); $display(\"a0 %0t\", $time); end\n"
                 "      begin @(a.e[1]); $display(\"a1 %0t\", $time); end\n"
                 "      begin #5 @(b.e[0]); $display(\"b0 %0t\", $time); "
                 "end\n"
                 "      begin\n"
                 "        #1 -> b.e[1]; #1 -> b.e[0]; #8 -> a.e[0];\n"
                 "      end\n"
                 "    join\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "a1 1\na0 2\nb0 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ShallowCopySim, ACopiedQueueOfEventsNamesTheSameEventsAndTakesOthers) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  event e [$];\n"
          "endclass\n"
          "module t;\n"
          "  event x, y;\n"
          "  C a = new;\n"
          "  C b;\n"
          "  int hits;\n"
          "  initial begin\n"
          "    a.e.push_back(x);\n"
          "    b = new a;\n"
          "    b.e.push_back(y);\n"
          "    #10 -> b.e[0];\n"
          "    #10 -> b.e[1];\n"
          "    #10 -> x;\n"
          "    #10 $display(\"%0d %0d %0d\", hits, a.e.size(), b.e.size());\n"
          "  end\n"
          "  initial begin @x; hits += $time == 10 ? 1 : 0; end\n"
          "  initial begin @y; hits += $time == 20 ? 10 : 0; end\n"
          "  initial begin #25 @(b.e[0]); hits += $time == 30 ? 100 : 0; end\n"
          "endmodule\n",
          f),
      "111 1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ShallowCopySim, ACopyIsMadeIntoAnElementOfAQueueOfHandles) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  static int made;\n"
                       "  int id;\n"
                       "  function new(); made++; id = made; endfunction\n"
                       "endclass\n"
                       "class H; C p; endclass\n"
                       "module t;\n"
                       "  C q [$];\n"
                       "  H h = new;\n"
                       "  initial begin\n"
                       "    h.p = new; h.p.id = 7;\n"
                       "    q[0] = new h.p; q[1] = new q[0];\n"
                       "    h.p.id = 8; q[1].id = 9;\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", q.size(),\n"
                       "             h.p.id, q[0].id, q[1].id, C::made);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 8 7 9 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ShallowCopySim, APropertysInitializerCopiesTheObjectAStaticPropertyHolds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  static int made;\n"
                 "  int id;\n"
                 "  function new(); made++; id = made; endfunction\n"
                 "endclass\n"
                 "class Q;\n"
                 "  static C first = new;\n"
                 "  C second = new first;\n"
                 "endclass\n"
                 "module t;\n"
                 "  Q q;\n"
                 "  initial begin\n"
                 "    Q::first.id = 7;\n"
                 "    q = new;\n"
                 "    Q::first.id = 8;\n"
                 "    $display(\"%0d %0d %0d\", Q::first.id, q.second.id,\n"
                 "             C::made);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "8 7 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
