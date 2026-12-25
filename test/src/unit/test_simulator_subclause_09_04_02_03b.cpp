#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ConditionalEventIffSim, IffConditionSetAboveLow64BitsFires) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [64:0] enable;\n"
      "  logic [31:0] count;\n"
      "  initial begin\n"
      "    clk = 0; enable = 0; count = 0;\n"
      "    enable[64] = 1'b1;\n"
      "    #1 clk = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always @(posedge clk iff enable)\n"
      "    count = count + 1;\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ConditionalEventIffSim, IffMultiBitGuardWithLowBitClearFires) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic [7:0] enable;\n"
      "  logic [31:0] count;\n"
      "  initial begin\n"
      "    clk = 0; enable = 8'hFE; count = 0;\n"
      "    #1 clk = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always @(posedge clk iff enable)\n"
      "    count = count + 1;\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ConditionalEventIffSim, IffConditionHighImpedanceSuppresses) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic clk;\n"
      "  logic enable;\n"
      "  logic [31:0] count;\n"
      "  initial begin\n"
      "    clk = 0; enable = 1'bz; count = 0;\n"
      "    #1 clk = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always @(posedge clk iff enable)\n"
      "    count = count + 1;\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(ConditionalEventIffSim, IffOnNamedEventFalseSuppresses) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event e;\n"
      "  logic en;\n"
      "  logic [31:0] count;\n"
      "  initial begin\n"
      "    en = 0; count = 0;\n"
      "  end\n"
      "  initial begin\n"
      "    @(e iff en);\n"
      "    count = 1;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 -> e;\n"
      "    #1 -> e;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(ConditionalEventIffSim, IffOnNamedEventTrueResumes) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event e;\n"
      "  logic en;\n"
      "  logic [31:0] count;\n"
      "  initial begin\n"
      "    en = 1; count = 0;\n"
      "  end\n"
      "  initial begin\n"
      "    @(e iff en);\n"
      "    count = 1;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 -> e;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ConditionalEventIffSim, IffGuardsOnlyItsOwnOperandOfAnOrList) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic a, b, c;\n"
      "  logic [31:0] count;\n"
      "  initial begin\n"
      "    a = 0; b = 0; c = 0;\n"
      "    #1 count = 0;\n"
      "    #1 a = 1;\n"
      "    #1 b = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "  always @(a iff c or b)\n"
      "    count = count + 1;\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ConditionalEventIffSim, ProceduralEventControlIffFalseKeepsWaiting) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic clk, en;\n"
      "  logic [31:0] count;\n"
      "  initial begin\n"
      "    clk = 0; en = 0; count = 0;\n"
      "  end\n"
      "  initial begin\n"
      "    @(posedge clk iff en);\n"
      "    count = 1;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 clk = 1;\n"
      "    #1 clk = 0;\n"
      "    #1 clk = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(ConditionalEventIffSim, ProceduralEventControlIffTrueResumes) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic clk, en;\n"
      "  logic [31:0] count;\n"
      "  initial begin\n"
      "    clk = 0; en = 1; count = 0;\n"
      "  end\n"
      "  initial begin\n"
      "    @(posedge clk iff en);\n"
      "    count = 1;\n"
      "  end\n"
      "  initial begin\n"
      "    #1 clk = 1;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "count");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ConditionalEventIffSim, AConditionNamesTheItemsOfTheWaitingInstance) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module sub(input logic clk);\n"
          "  logic en = 1, off = 0, only = 1, a = 0;\n"
          "  event ev;\n"
          "  int on_port, on_any, on_event, never, alone;\n"
          "  always @(posedge clk iff en) on_port++;\n"
          "  always @(a iff en) on_any++;\n"
          "  always @(ev iff en) on_event++;\n"
          "  always @(posedge clk iff off) never++;\n"
          "  always @(posedge clk iff only) alone++;\n"
          "endmodule\n"
          "module top;\n"
          "  logic clk = 0, en = 0, off = 1;\n"
          "  sub u(clk);\n"
          "  initial begin\n"
          "    #1 clk = 1; u.a = 1; -> u.ev;\n"
          "    #1 $display(\"%0d %0d %0d %0d %0d\", u.on_port, u.on_any,\n"
          "                u.on_event, u.never, u.alone);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 1 0 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConditionalEventIffSim, ACountedEventControlReadsItsOwnCondition) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub(input logic clk);\n"
                       "  logic en = 1;\n"
                       "  event ev;\n"
                       "  int x, y;\n"
                       "  initial x = repeat (2) @(posedge clk iff en) 5;\n"
                       "  initial y = repeat (2) @(ev iff en) 6;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic clk = 0, en = 0;\n"
                       "  sub u(clk);\n"
                       "  initial begin\n"
                       "    #1 clk = 1; -> u.ev;\n"
                       "    #1 clk = 0; $display(\"%0d %0d\", u.x, u.y);\n"
                       "    #1 clk = 1; -> u.ev;\n"
                       "    #1 $display(\"%0d %0d\", u.x, u.y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0\n5 6\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConditionalEventIffSim, AConditionNamesAnItemOfItsBlockOrATasksArgument) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module top;\n"
                "  logic clk = 0, en = 0, pass = 0;\n"
                "  int when_open, when_shut;\n"
                "  if (1) begin : g\n"
                "    logic en = 1;\n"
                "    int n;\n"
                "    always @(posedge clk iff en) n++;\n"
                "  end\n"
                "  task automatic wait_for(input logic pass, output int at);\n"
                "    @(posedge clk iff pass) at = $time;\n"
                "  endtask\n"
                "  initial wait_for(1, when_open);\n"
                "  initial wait_for(0, when_shut);\n"
                "  initial begin\n"
                "    #1 clk = 1;\n"
                "    #1 $display(\"%0d %0d %0d\", g.n, when_open, when_shut);\n"
                "  end\n"
                "endmodule\n",
                f),
            "1 1 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConditionalEventIffSim, AConditionInAMethodNamesTheProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module top;\n"
                 "  logic clk = 0;\n"
                 "  bit en = 0;\n"
                 "  class C;\n"
                 "    bit en = 1;\n"
                 "    int p;\n"
                 "    static int s;\n"
                 "    int on_clock, on_own, on_static;\n"
                 "    task wait_clock();\n"
                 "      @(posedge clk iff en) on_clock = $time;\n"
                 "    endtask\n"
                 "    task wait_own();\n"
                 "      @(p iff en) on_own = $time;\n"
                 "    endtask\n"
                 "    task wait_static();\n"
                 "      @(s iff en) on_static = $time;\n"
                 "    endtask\n"
                 "  endclass\n"
                 "  C c = new;\n"
                 "  initial begin\n"
                 "    fork\n"
                 "      c.wait_clock();\n"
                 "      c.wait_own();\n"
                 "      c.wait_static();\n"
                 "    join_none\n"
                 "    #1 clk = 1; c.p = 1; C::s = 1;\n"
                 "    #1 $display(\"%0d %0d %0d\", c.on_clock, c.on_own,\n"
                 "                c.on_static);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConditionalEventIffSim, AFalseConditionLetsNoChangeOfAnExpressionWake) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int a = 0, b = 0, woke = -1;\n"
                       "  bit en = 0;\n"
                       "  initial begin @(a + b iff en); woke = $time; end\n"
                       "  initial begin\n"
                       "    #1 a = 1;\n"
                       "    #1 en = 1;\n"
                       "    #1 b = 1;\n"
                       "    #1 $display(\"%0d\", woke);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConditionalEventIffSim, AFalseConditionLetsNoChangeOfAPropertyWake) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  bit en = 0;\n"
                       "  class C;\n"
                       "    int p;\n"
                       "    static int s;\n"
                       "  endclass\n"
                       "  C c = new;\n"
                       "  int on_p = -1, on_s = -1;\n"
                       "  initial begin @(c.p iff en) on_p = $time; end\n"
                       "  initial begin @(C::s iff en) on_s = $time; end\n"
                       "  initial begin\n"
                       "    #1 c.p = 1; C::s = 1;\n"
                       "    #1 en = 1;\n"
                       "    #1 c.p = 2; C::s = 2;\n"
                       "    #1 $display(\"%0d %0d\", on_p, on_s);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConditionalEventIffSim,
     ACountedEventControlCountsOnlyWhileItsConditionHolds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic clk = 0, en = 0;\n"
                 "  event ev;\n"
                 "  int x, y, x_at = -1, y_at = -1;\n"
                 "  initial begin\n"
                 "    x = repeat (2) @(posedge clk iff en) 5;\n"
                 "    x_at = $time;\n"
                 "  end\n"
                 "  initial begin\n"
                 "    y = repeat (2) @(ev iff en) 6;\n"
                 "    y_at = $time;\n"
                 "  end\n"
                 "  initial begin\n"
                 "    #1 clk = 1; -> ev;\n"
                 "    #1 clk = 0; en = 1;\n"
                 "    #1 clk = 1; -> ev;\n"
                 "    #1 clk = 0;\n"
                 "    #1 clk = 1; -> ev;\n"
                 "    #1 $display(\"%0d %0d %0d %0d\", x, x_at, y, y_at);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5 5 6 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConditionalEventIffSim, AFunctionsWriteLeavesAConditionItsOwnNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module src;\n"
                       "  logic clk = 0, en = 0, off = 1;\n"
                       "  function void tick(); clk = 1; endfunction\n"
                       "  initial #2 tick();\n"
                       "endmodule\n"
                       "module top;\n"
                       "  src u();\n"
                       "  logic en = 1, off = 0;\n"
                       "  int counted, never;\n"
                       "  always @(posedge u.clk iff en) counted++;\n"
                       "  always @(posedge u.clk iff off) never++;\n"
                       "  initial #4 $display(\"%0d %0d\", counted, never);\n"
                       "endmodule\n",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConditionalEventIffSim, AHierarchicalWriteLeavesAConditionItsOwnNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module sub;\n"
                 "  logic clk = 0, en = 1;\n"
                 "  int counted;\n"
                 "  always @(posedge clk iff en) counted++;\n"
                 "endmodule\n"
                 "module top;\n"
                 "  sub u();\n"
                 "  logic en = 0, off = 1;\n"
                 "  int when_open, when_shut;\n"
                 "  task automatic wait_open(output int at);\n"
                 "    logic en = 1;\n"
                 "    @(posedge u.clk iff en) at = $time;\n"
                 "  endtask\n"
                 "  task automatic wait_shut(output int at);\n"
                 "    logic off = 0;\n"
                 "    @(posedge u.clk iff off) at = $time;\n"
                 "  endtask\n"
                 "  initial wait_open(when_open);\n"
                 "  initial wait_shut(when_shut);\n"
                 "  initial begin\n"
                 "    #1 u.clk = 1;\n"
                 "    #1 $display(\"%0d %0d %0d\", u.counted, when_open,\n"
                 "                when_shut);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1 0\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
