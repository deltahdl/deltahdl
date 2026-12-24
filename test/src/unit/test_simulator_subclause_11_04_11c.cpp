#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ConditionalQueueSim, InAMethodAQueueAndADynamicArrayTakeTheChosenOne) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int mq [$] = '{11, 12};\n"
                       "  int md [] = '{13};\n"
                       "  class C;\n"
                       "    int kq [$] = '{4, 5, 6};\n"
                       "    int kd [] = '{7, 8};\n"
                       "    int pq [$];\n"
                       "    int pd [];\n"
                       "    function void m(bit c);\n"
                       "      int la [$] = '{1};\n"
                       "      int lb [] = '{2, 3, 9};\n"
                       "      int lq [$];\n"
                       "      int ld [];\n"
                       "      lq = c ? la : kq;\n"
                       "      ld = c ? lb : kd;\n"
                       "      pq = c ? kq : mq;\n"
                       "      this.pd = c ? md : lb;\n"
                       "      $display(\"%p %p %p %p\", lq, ld, pq, pd);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C o = new;\n"
                       "  initial begin\n"
                       "    o.m(1);\n"
                       "    o.m(0);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{1} '{2, 3, 9} '{4, 5, 6} '{13}\n"
            "'{4, 5, 6} '{7, 8} '{11, 12} '{2, 3, 9}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalQueueSim, ADeclarationAndNewCopyTheChosenOne) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit c = 1;\n"
                       "  class C;\n"
                       "    int ka [$] = '{1, 2};\n"
                       "    int kb [$] = '{3};\n"
                       "    int da [] = '{4, 5, 6};\n"
                       "    int db [] = '{7};\n"
                       "    int kq [$] = c ? ka : kb;\n"
                       "    int kd [] = new[2](c ? da : db);\n"
                       "    function void m();\n"
                       "      int lq [$] = c ? kb : ka;\n"
                       "      int ld [];\n"
                       "      ld = new[4](c ? db : da);\n"
                       "      $display(\"%p %p %p %p\", kq, kd, lq, ld);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C o;\n"
                       "  initial begin\n"
                       "    o = new;\n"
                       "    o.m();\n"
                       "    c = 0;\n"
                       "    o = new;\n"
                       "    o.m();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{1, 2} '{4, 5} '{3} '{7, 0, 0, 0}\n"
            "'{3} '{7, 0} '{1, 2} '{4, 5, 6, 0}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalQueueSim, TheChosenOperandMayBeAnyArrayExpression) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  int pa [$] = '{20, 21, 22};\n"
                       "endpackage\n"
                       "module t;\n"
                       "  typedef int iq_t [$];\n"
                       "  typedef struct { int m [$]; } s_t;\n"
                       "  int calls;\n"
                       "  function automatic iq_t f(int n);\n"
                       "    calls++;\n"
                       "    return '{n, n + 1};\n"
                       "  endfunction\n"
                       "  s_t s;\n"
                       "  int a [$] = '{1, 2, 3, 4};\n"
                       "  int q [$];\n"
                       "  bit c;\n"
                       "  initial begin\n"
                       "    s.m = '{30};\n"
                       "    repeat (2) begin\n"
                       "      c = !c;\n"
                       "      q = c ? f(10) : a[1:3];\n"
                       "      $write(\"%p \", q);\n"
                       "      q = c ? s.m : pk::pa;\n"
                       "      $write(\"%p \", q);\n"
                       "      q = c ? iq_t'{5, 6, 7} : '{8};\n"
                       "      $display(\"%p %0d\", q, calls);\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{10, 11} '{30} '{5, 6, 7} 1\n'{2, 3, 4} '{20, 21, 22} '{8} 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalQueueSim, AConditionalMayBeAnOperandOfAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a [$] = '{1, 2};\n"
                       "  int b [$] = '{3};\n"
                       "  int e [$] = '{4, 5, 6};\n"
                       "  int q [$];\n"
                       "  initial begin\n"
                       "    for (int i = 0; i < 4; i++) begin\n"
                       "      q = i[1] ? a : i[0] ? b : e;\n"
                       "      $write(\"%p \", q);\n"
                       "      q = (i[1] ? (i[0] ? b : e) : a);\n"
                       "      $display(\"%p\", q);\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{4, 5, 6} '{1, 2}\n"
            "'{3} '{1, 2}\n"
            "'{1, 2} '{4, 5, 6}\n"
            "'{1, 2} '{3}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalQueueSim, AReturnAnArgumentAndANonblockingAssignmentTakeIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int iq_t [$];\n"
                       "  int a [$] = '{1, 2};\n"
                       "  int b [$] = '{3, 4, 5};\n"
                       "  int q [$];\n"
                       "  int n [$];\n"
                       "  bit c;\n"
                       "  function automatic iq_t pick(bit s);\n"
                       "    return s ? a : b;\n"
                       "  endfunction\n"
                       "  function automatic int total(int v [$]);\n"
                       "    return v.sum();\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    repeat (2) begin\n"
                       "      c = !c;\n"
                       "      q = pick(c);\n"
                       "      n <= c ? b : a;\n"
                       "      #1 $display(\"%p %p %0d\", q, n,\n"
                       "                  total(c ? a : b));\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{1, 2} '{3, 4, 5} 3\n'{3, 4, 5} '{1, 2} 12\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalQueueSim, InAMethodAnUnknownPredicateMergesTheOperands) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int kq [$] = '{1, 2, 3};\n"
                       "    logic [3:0] ld [];\n"
                       "    int calls;\n"
                       "    function int mark(int n);\n"
                       "      calls++;\n"
                       "      return n;\n"
                       "    endfunction\n"
                       "    function void m(logic c);\n"
                       "      logic [3:0] la [] = '{4'd5, 4'd6};\n"
                       "      logic [3:0] lb [] = '{4'd7, 4'd6};\n"
                       "      int lq [$];\n"
                       "      lq = c ? kq : '{1, 9, 3};\n"
                       "      ld = c ? la : lb;\n"
                       "      $write(\"%p %b %b \", lq, ld[0], ld[1]);\n"
                       "      lq = c ? '{mark(1)} : '{mark(1)};\n"
                       "      $write(\"%p %0d \", lq, calls);\n"
                       "      lq = c ? kq : '{1, 2};\n"
                       "      $display(\"%0d\", lq.size());\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C o = new;\n"
                       "  initial o.m(1'bx);\n"
                       "endmodule\n",
                       f),
            "'{1, 0, 3} xxxx 0110 '{1} 2 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalQueueSim, RowsAreChosenWholeAndMergedRowByRow) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int qa [$][$] = '{'{1, 2}, '{3}, '{5}};\n"
                       "  int qb [$][$] = '{'{1, 2}, '{4}, '{5, 6}};\n"
                       "  int e [$] = '{7, 8};\n"
                       "  int r [$][$];\n"
                       "  logic c = 1;\n"
                       "  initial begin\n"
                       "    r = c ? qa : qb;\n"
                       "    $display(\"%p\", r);\n"
                       "    r[0] = c ? qb[2] : e;\n"
                       "    r[2] = c ? e : qb[2];\n"
                       "    $display(\"%p\", r);\n"
                       "    c = 1'bx;\n"
                       "    r = c ? qa : qb;\n"
                       "    $display(\"%p\", r);\n"
                       "    r[1] = c ? e : '{7, 9};\n"
                       "    $display(\"%p\", r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "'{'{1, 2}, '{3}, '{5}}\n"
            "'{'{5, 6}, '{3}, '{7, 8}}\n"
            "'{'{1, 2}, '{}, '{}}\n"
            "'{'{1, 2}, '{7, 0}, '{}}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalQueueSim, APatternInThePredicateBindsForTheFirstOperand) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  typedef union tagged { void Invalid; int Valid; } vi_t;\n"
                "  vi_t v;\n"
                "  logic x = 1'bx;\n"
                "  int q [$];\n"
                "  initial begin\n"
                "    v = tagged Valid 7;\n"
                "    q = v matches tagged Valid .n ? '{n, n + 1} : '{9};\n"
                "    $write(\"%p \", q);\n"
                "    q = v matches tagged Valid .n &&& x ? '{n, 2} : '{7, 3};\n"
                "    $write(\"%p \", q);\n"
                "    v = tagged Invalid;\n"
                "    q = v matches tagged Valid .n ? '{n, n + 1} : '{9};\n"
                "    $display(\"%p\", q);\n"
                "  end\n"
                "endmodule\n",
                f),
            "'{7, 8} '{7, 0} '{9}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalCallSim, ARandomizeNamedAloneRunsOnlyWhenChosen) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class P;\n"
                       "  rand bit [3:0] v;\n"
                       "  constraint k { v == 5; }\n"
                       "  function int go(bit c);\n"
                       "    return c ? randomize() : 7;\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  P p = new;\n"
                       "  int x;\n"
                       "  initial begin\n"
                       "    p.v = 2;\n"
                       "    x = p.go(0);\n"
                       "    $write(\"%0d %0d \", x, p.v);\n"
                       "    x = p.go(1);\n"
                       "    $display(\"%0d %0d\", x, p.v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7 2 1 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalCallSim, AnEnumerationsNameIsAStringWithNoObjectAlive) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum {RED, GREEN} color_t;\n"
                       "  color_t e = GREEN;\n"
                       "  logic c;\n"
                       "  string s;\n"
                       "  initial begin\n"
                       "    c = 1;\n"
                       "    s = c ? e.name() : \"zz\";\n"
                       "    $write(\"[%s]\", s);\n"
                       "    $write(\"%b\", (c ? \"b\" : e.name()) < \"abc\");\n"
                       "    c = 0;\n"
                       "    s = c ? e.name() : \"zz\";\n"
                       "    $write(\"[%s]\", s);\n"
                       "    $write(\"%b\", (c ? e.name() : \"b\") < \"abc\");\n"
                       "    c = 1'bx;\n"
                       "    s = c ? e.name() : \"zz\";\n"
                       "    $display(\"[%s]\", s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "[GREEN]0[zz]0[]\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ConditionalCallSim, APropertyCalledNameGivesTheHandleItHolds) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class N;\n"
                       "  int v = 7;\n"
                       "endclass\n"
                       "class O;\n"
                       "  N name = new;\n"
                       "endclass\n"
                       "module t;\n"
                       "  O o = new;\n"
                       "  N r;\n"
                       "  bit c = 1;\n"
                       "  initial begin\n"
                       "    r = c ? o.name : null;\n"
                       "    $write(\"%0d \", r.v);\n"
                       "    c = 0;\n"
                       "    r = c ? o.name : null;\n"
                       "    $display(\"%b\", r == null);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
