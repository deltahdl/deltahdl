#include <gtest/gtest.h>

#include <string_view>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_lower_run.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"
#include "simulator/net.h"
#include "simulator/variable.h"

namespace {

TEST(EventTriggerSimulator, NonblockingTriggerUnblocksWaiter) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    @(ev);\n"
      "    result = 77;\n"
      "  end\n"
      "  initial begin\n"
      "    #5 ->> ev;\n"
      "    #2 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 77u);
}

TEST(EventTriggerSimulator, NonblockingTriggerWithDelay) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    @(ev);\n"
      "    result = 88;\n"
      "  end\n"
      "  initial begin\n"
      "    ->> #10 ev;\n"
      "    #20 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 88u);
}

TEST(EventTriggerSimulator, NonblockingTriggerDefersToNbaRegion) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    ->> ev;\n"
      "    @(ev);\n"
      "    result = 99;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(EventTriggerSimulator, BlockingTriggerIsOneShotAndLost) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    result = 7;\n"
      "    -> ev;\n"
      "    @(ev);\n"
      "    result = 42;\n"
      "  end\n"
      "  initial #100 $finish;\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 7u);
}

TEST(EventTriggerSimulator, BlockingTriggerHierarchicalTarget) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module sub;\n"
      "  event ev;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    @(ev);\n"
      "    result = 9;\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  sub s();\n"
      "  initial begin\n"
      "    #5 -> s.ev;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "s.result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 9u);
}

TEST(EventTriggerSimulator, NonblockingTriggerHierarchicalTarget) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module sub;\n"
      "  event ev;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    @(ev);\n"
      "    result = 9;\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  sub s();\n"
      "  initial begin\n"
      "    #5 ->> s.ev;\n"
      "    #2 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "s.result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 9u);
}

TEST(EventTriggerSimulator, NonblockingTriggerCoexistsWithNonblockingAssign) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic [31:0] x, result;\n"
      "  initial begin\n"
      "    x = 0;\n"
      "    result = 0;\n"
      "    @(ev);\n"
      "    result = x;\n"
      "  end\n"
      "  initial begin\n"
      "    x <= 5;\n"
      "    ->> ev;\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 5u);
}

TEST(EventTriggerSimulator, TriggerUnblocksMultipleWaiters) {
  LowerFixture f;
  auto [a, b] = RunModuleTwoVars(f,
                                 "module t;\n"
                                 "  event ev;\n"
                                 "  logic [7:0] a, b;\n"
                                 "  initial begin\n"
                                 "    @(ev);\n"
                                 "    a = 8'd11;\n"
                                 "  end\n"
                                 "  initial begin\n"
                                 "    @(ev);\n"
                                 "    b = 8'd22;\n"
                                 "  end\n"
                                 "  initial begin\n"
                                 "    #5 -> ev;\n"
                                 "    #1 $finish;\n"
                                 "  end\n"
                                 "endmodule\n",
                                 "a", "b");
  EXPECT_EQ(a, 11u);
  EXPECT_EQ(b, 22u);
}

TEST(EventTriggerSimulator, NonblockingTriggerWaitsForEventControl) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic clk;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    @(ev);\n"
      "    result = 55;\n"
      "  end\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    clk = 0;\n"
      "    ->> @(posedge clk) ev;\n"
      "    #5 clk = 1;\n"
      "    #5 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 55u);
}

TEST(EventTriggerSimulator, NonblockingTriggerGatedOnEventControl) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic clk;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    @(ev);\n"
      "    result = 55;\n"
      "  end\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    clk = 0;\n"
      "    ->> @(posedge clk) ev;\n"
      "    #10 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(EventTriggerSimulator, NonblockingTriggerRepeatEventControl) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  event ev;\n"
      "  logic clk;\n"
      "  logic [31:0] result, mid;\n"
      "  initial begin\n"
      "    @(ev);\n"
      "    result = 55;\n"
      "  end\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    clk = 0;\n"
      "    ->> repeat(2) @(posedge clk) ev;\n"
      "    #5 clk = 1;\n"
      "    #2 clk = 0;\n"
      "    #2 mid = result;\n"
      "    #2 clk = 1;\n"
      "    #5 $finish;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();

  auto* mid = f.ctx.FindVariable("mid");
  auto* result = f.ctx.FindVariable("result");
  ASSERT_NE(mid, nullptr);
  ASSERT_NE(result, nullptr);
  EXPECT_EQ(mid->value.ToUint64(), 0u);
  EXPECT_EQ(result->value.ToUint64(), 55u);
}

TEST(NamedEventSim, EventPassedToAnInputFormalIsTheCallersEvent) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event done, e;\n"
      "  int t1, t2, r;\n"
      "  task trigger(event ev); -> ev; endtask\n"
      "  task waiter(event ev); @ev; t2 = $time; endtask\n"
      "  initial begin\n"
      "    fork\n"
      "      begin @done; t1 = $time; end\n"
      "      #1 trigger(done);\n"
      "      waiter(e);\n"
      "      #2 -> e;\n"
      "    join\n"
      "    r = t1 * 10 + t2;\n"
      "  end\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 12u);
}

TEST(NamedEventSim, LoopGenerateEventTriggeredByItsPath) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  int at;\n"
      "  for (genvar i = 0; i < 2; i++) begin : g\n"
      "    event e;\n"
      "  end\n"
      "  initial fork\n"
      "    begin @g[1].e; at = $time; end\n"
      "    #2 -> g[1].e;\n"
      "  join\n"
      "endmodule\n",
      f, "at");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(NamedEventSim, EventArrayElementsAreEventsOfTheirOwn) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event arr[2];\n"
      "  event m[string];\n"
      "  int t1, t2, r;\n"
      "  initial begin\n"
      "    fork\n"
      "      begin @(arr[1]); t1 = $time; end\n"
      "      begin #1 -> arr[0]; #1 -> arr[1]; end\n"
      "    join\n"
      "    fork\n"
      "      begin @(m[\"k\"]); t2 = $time; end\n"
      "      #2 -> m[\"k\"];\n"
      "    join\n"
      "    r = t1 * 10 + t2;\n"
      "  end\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 24u);
}

TEST(NamedEventSim, ChangingAnEventArrayIndexMakesNoEventOccur) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev[2];\n"
      "  event grid[2][2];\n"
      "  int i, j, k, n, hits;\n"
      "  initial begin @(ev[i]); hits += 1; end\n"
      "  initial begin @(grid[j][k]); hits += 10; end\n"
      "  initial begin @(ev[n]); hits += 100; end\n"
      "  initial begin #1 i = 1; #1 j = 1; #1 k = 1; #1 n <= 1; end\n"
      "  initial #10 $finish;\n"
      "endmodule\n",
      f, "hits");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(NamedEventSim, TriggeringTheIndexedEventArrayElementWakesTheWaiter) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev[2];\n"
      "  event grid[2][2];\n"
      "  int i = 1, j = 1, k = 0, a, b, r;\n"
      "  initial begin @(ev[i]); a = $time; end\n"
      "  initial begin @(grid[j][k]); b = $time; end\n"
      "  initial begin #2 -> ev[1]; #1 -> grid[1][0]; end\n"
      "  initial #10 r = a * 10 + b;\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 23u);
}

TEST(NamedEventSim, MultidimensionalEventArrayLeavesAreEvents) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event grid[2][3];\n"
      "  int j = 1, k = 2, a, b, c, r;\n"
      "  initial begin @(grid[1][2]); a = $time; end\n"
      "  initial begin #2 wait (grid[0][1].triggered); b = $time; end\n"
      "  initial begin @(grid[1][1]); c = 9; end\n"
      "  initial begin #1 -> grid[j][k]; #1 -> grid[0][1]; end\n"
      "  initial #10 r = a * 10 + b + c;\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 12u);
}

TEST(EventTriggerSimulator, NonblockingTriggerFiresAnEventArrayElement) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event one[2];\n"
      "  event grid[2][2];\n"
      "  event m[string];\n"
      "  event q[$];\n"
      "  event e;\n"
      "  int i = 1, hits;\n"
      "  initial q.push_back(e);\n"
      "  initial begin @(one[1]); hits += $time == 2 ? 1 : 0; end\n"
      "  initial begin @(grid[1][0]); hits += $time == 2 ? 10 : 0; end\n"
      "  initial begin @(m[\"k\"]); hits += $time == 2 ? 100 : 0; end\n"
      "  initial begin @(e); hits += $time == 2 ? 1000 : 0; end\n"
      "  initial begin\n"
      "    #2 ->> one[i];\n"
      "    ->> grid[1][0];\n"
      "    ->> m[\"k\"];\n"
      "    ->> q[0];\n"
      "  end\n"
      "  initial #10 $finish;\n"
      "endmodule\n",
      f, "hits");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1111u);
}

TEST(EventTriggerSimulator,
     NonblockingTriggerOfAnElementSetsItsTriggeredState) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event one[2];\n"
      "  int t1;\n"
      "  initial begin #3 wait (one[1].triggered); t1 = $time; end\n"
      "  initial #3 ->> one[1];\n"
      "  initial #10 $finish;\n"
      "endmodule\n",
      f, "t1");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 3u);
}

TEST(EventTriggerSimulator, NonblockingTriggerFiresAClassEventProperty) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "class C;\n"
      "  event ev;\n"
      "endclass\n"
      "module t;\n"
      "  C h = new;\n"
      "  int t1;\n"
      "  initial begin @(h.ev); t1 = $time; end\n"
      "  initial #4 ->> h.ev;\n"
      "  initial #10 $finish;\n"
      "endmodule\n",
      f, "t1");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 4u);
}

TEST(EventTriggerSimulator, NonblockingTriggerKeepsAWaiterItsIffRefuses) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  bit en;\n"
      "  int t1 = -1;\n"
      "  initial begin @(ev iff en); t1 = $time; end\n"
      "  initial begin #1 ->> ev; #1 en = 1; ->> ev; end\n"
      "  initial #10 $finish;\n"
      "endmodule\n",
      f, "t1");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(EventTriggerSimulator, ATriggerOfAnElementThatDoesNotExistWakesNobody) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  event ev[2];\n"
                       "  event grid[2][2];\n"
                       "  event dyn[];\n"
                       "  event qq[$][$];\n"
                       "  class C;\n"
                       "    event evs[2];\n"
                       "    task kick(); -> evs[1]; endtask\n"
                       "  endclass\n"
                       "  C c = new;\n"
                       "  int i = 5, n = 0;\n"
                       "  initial begin @(ev[0]); n++; end\n"
                       "  initial begin @(grid[1][0]); n++; end\n"
                       "  initial begin\n"
                       "    #1 -> ev[i]; -> grid[i][0]; -> dyn[0];\n"
                       "    -> qq[0][0]; c.kick();\n"
                       "    #1 $display(\"%0d %0t\", n, $time);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventTriggerSimulator, ANonblockingTriggerOfNoCountOrNoEventDoesNotWait) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  event ev;\n"
                       "  event q[$];\n"
                       "  logic clk = 0;\n"
                       "  initial begin @(ev); $display(\"ev %0t\", $time); "
                       "end\n"
                       "  initial begin\n"
                       "    #3 ->> repeat (0) @(posedge clk) ev;\n"
                       "    ->> q[0];\n"
                       "    #4 clk = 1;\n"
                       "    $display(\"end %0t\", $time);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "ev 3\nend 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventTriggerSimulator, ANonblockingTriggerWaitsForItsOwnInstancesEvent) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  logic go = 0;\n"
                       "  event one, two;\n"
                       "  initial begin\n"
                       "    ->> @(go) one;\n"
                       "    ->> repeat (2) @(go) two;\n"
                       "  end\n"
                       "  initial begin @(one); $display(\"one %0t\", $time); "
                       "end\n"
                       "  initial begin @(two); $display(\"two %0t\", $time); "
                       "end\n"
                       "  initial begin #3 go = 1; #1 go = 0; end\n"
                       "endmodule\n"
                       "module t;\n"
                       "  leaf u();\n"
                       "endmodule\n",
                       f),
            "one 3\ntwo 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, AnElementOfAClassesEventArrayWakesItsWaiter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  event ca [1:3]; event cm [0:1][3:5]; event cd [];\n"
          "  static event sa [-1:1]; static event sm [0:1][3:5];\n"
          "  event fq [2][$];\n"
          "  function new(); cd = new[1]; cd = new[2](cd); endfunction\n"
          "  task hold(); @(ca[3]); $display(\"own %0t\", $time); endtask\n"
          "  function void wake(); -> ca[3]; endfunction\n"
          "endclass\n"
          "module t;\n"
          "  C c = new, other = new;\n"
          "  event x;\n"
          "  logic [1:0] none;\n"
          "  int far = 7;\n"
          "  initial begin @(c.ca[2]); $display(\"ca %0t\", $time); end\n"
          "  initial begin @(c.cm[1][4]); $display(\"cm %0t\", $time); end\n"
          "  initial begin @(c.cd[0]); $display(\"c0 %0t\", $time); end\n"
          "  initial begin @(c.cd[1]); $display(\"c1 %0t\", $time); end\n"
          "  initial begin @(C::sa[-1]); $display(\"sa %0t\", $time); end\n"
          "  initial begin @(C::sm[1][4]); $display(\"sm %0t\", $time); end\n"
          "  initial begin #1 @(c.fq[1][0]); $display(\"fq %0t\", $time); "
          "end\n"
          "  initial c.hold();\n"
          "  initial begin\n"
          "    c.fq[1].push_back(x);\n"
          "    #1 -> other.ca[2]; -> c.ca[1]; -> c.ca[none]; -> c.ca[far];\n"
          "    -> other.cm[1][4]; -> c.cm[0][4]; -> other.cd[1];\n"
          "    -> c.sa[1]; -> c.sm[1][3];\n"
          "    #1 -> c.ca[2];\n"
          "    #1 -> c.cm[1][4];\n"
          "    #1 -> c.cd[1];\n"
          "    #1 -> c.cd[0];\n"
          "    #1 -> other.sa[-1];\n"
          "    #1 -> c.sm[1][4];\n"
          "    #1 c.wake();\n"
          "    #1 -> x;\n"
          "  end\n"
          "endmodule\n",
          f),
      "ca 2\ncm 3\nc1 4\nc0 5\nsa 6\nsm 7\nown 8\nfq 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, AnElementOfAnEventArrayOfAnyScopeWakesItsWaiter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package pk;\n"
          "  event pa [1:3]; event pm [0:1][3:5]; event pr [2][];\n"
          "  function void grow(); pr[1] = new[2]; endfunction\n"
          "  function void wake(int i); -> pa[i]; endfunction\n"
          "  function void wake_row(); -> pm[1][4]; endfunction\n"
          "  task hold(); @(pa[1]); $display(\"own %0t\", $time); endtask\n"
          "endpackage\n"
          "event ua [0:1];\n"
          "function void unit_wake(); -> ua[1]; endfunction\n"
          "module leaf; event ea [1:0]; event em [2][2]; endmodule\n"
          "module t;\n"
          "  import pk::*;\n"
          "  leaf u();\n"
          "  int far = 9;\n"
          "  initial hold();\n"
          "  initial begin @(pa[2]); $display(\"imported %0t\", $time); end\n"
          "  initial begin @(pk::pa[3]); $display(\"scoped %0t\", $time); end\n"
          "  initial begin @(pk::pm[1][4]); $display(\"pm %0t\", $time); end\n"
          "  initial begin #1 @(pk::pr[1][1]); $display(\"pr %0t\", $time); "
          "end\n"
          "  initial begin @(ua[1]); $display(\"unit %0t\", $time); end\n"
          "  initial begin @($unit::ua[0]); $display(\"$unit %0t\", $time); "
          "end\n"
          "  initial begin @(u.ea[0]); $display(\"ea %0t\", $time); end\n"
          "  initial begin @(u.em[1][0]); $display(\"em %0t\", $time); end\n"
          "  initial begin\n"
          "    grow();\n"
          "    #1 -> pa[far]; -> u.ea[far]; -> u.ea[1]; -> u.em[0][1];\n"
          "    -> pm[0][4]; -> pr[0][1]; -> pr[1][0];\n"
          "    #1 wake(1);\n"
          "    #1 -> pa[2];\n"
          "    #1 wake(3);\n"
          "    #1 wake_row();\n"
          "    #1 -> pr[1][1];\n"
          "    #1 unit_wake();\n"
          "    #1 -> ua[0];\n"
          "    #1 -> u.ea[0];\n"
          "    #1 -> u.em[1][0];\n"
          "  end\n"
          "endmodule\n",
          f),
      "own 2\nimported 3\nscoped 4\npm 5\npr 6\nunit 7\n$unit 8\nea 9\n"
      "em 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, AnElementOfARowOfAClassesEventArrayWakesItsWaiter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  event cr [2][]; static event sr [2][]; event dd [][];\n"
          "  function new();\n"
          "    cr[1] = new[2]; sr[0] = new[1]; dd = new[2]; dd[1] = new[1];\n"
          "  endfunction\n"
          "  task hold(); @(cr[1][0]); $display(\"own %0t\", $time); endtask\n"
          "  function void wake(); -> cr[1][0]; endfunction\n"
          "endclass\n"
          "module t;\n"
          "  C c = new, other = new;\n"
          "  initial c.hold();\n"
          "  initial begin @(c.cr[1][1]); $display(\"cr %0t\", $time); end\n"
          "  initial begin @(C::sr[0][0]); $display(\"sr %0t\", $time); end\n"
          "  initial begin @(c.dd[1][0]); $display(\"dd %0t\", $time); end\n"
          "  initial begin\n"
          "    #1 -> other.cr[1][1]; -> other.dd[1][0]; -> c.cr[0][0];\n"
          "    other.wake();\n"
          "    #1 -> c.cr[1][1];\n"
          "    #1 -> other.sr[0][0];\n"
          "    #1 -> c.dd[1][0];\n"
          "    #1 c.wake();\n"
          "  end\n"
          "endmodule\n",
          f),
      "cr 2\nsr 3\ndd 4\nown 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, AnUnknownOrOutlyingIndexTriggersNoElement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  event ea [4]; event em [2][2]; event en [-1:1];\n"
          "  logic ix, iz = 1'bz, zero = 0;\n"
          "  logic [1:0] half = 2'b1x, two = 2;\n"
          "  longint far = 64'h1_0000_0000;\n"
          "  int unsigned top = 32'hffff_ffff;\n"
          "  byte minus = -1;\n"
          "  initial begin @(ea[0]); $display(\"ea0 %0t\", $time); end\n"
          "  initial begin @(ea[2]); $display(\"ea2 %0t\", $time); end\n"
          "  initial begin @(em[0][1]); $display(\"em01 %0t\", $time); end\n"
          "  initial begin @(em[1][0]); $display(\"em10 %0t\", $time); end\n"
          "  initial begin @(en[-1]); $display(\"en %0t\", $time); end\n"
          "  initial begin\n"
          "    #1 -> ea[ix]; -> ea[iz]; -> ea[half]; -> ea[far];\n"
          "    -> em[ix][1]; -> em[1][ix]; -> en[top];\n"
          "    ->> ea[ix]; ->> ea[half];\n"
          "    #1 -> ea[zero];\n"
          "    #1 ->> ea[two];\n"
          "    #1 -> em[zero][1];\n"
          "    #1 -> em[1][zero];\n"
          "    #1 -> en[minus];\n"
          "  end\n"
          "endmodule\n",
          f),
      "ea0 2\nea2 3\nem01 4\nem10 5\nen 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, AnUnknownIndexOfAnAssociativeArrayTriggersNoElement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  event aa [int], e;\n"
                 "  logic [7:0] i;\n"
                 "  initial begin\n"
                 "    aa[0] = e;\n"
                 "    fork begin @(aa[0]); $display(\"%0t\", $time); end\n"
                 "    join_none\n"
                 "    #1 -> aa[i];\n"
                 "    #1 i = 0;\n"
                 "    -> aa[i];\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2\n");
  const auto& diags = f.diag.Diagnostics();
  constexpr const char* kUnknown = "associative array 'aa': index contains x/z";
  EXPECT_TRUE(ReportedWarning(diags, kUnknown, 8, "7.8.6"));
  EXPECT_FALSE(ReportedWarning(diags, kUnknown, 10, "7.8.6"));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, AStringLiteralAndAStringVariableNameOneEvent) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  event m [string], n [string][int], e1, e2, e3;\n"
          "  string s = \"k\", none = \"\";\n"
          "  byte b = -1;\n"
          "  initial begin\n"
          "    m[\"k\"] = e1; m[\"\"] = e2; n[\"k\"][-1] = e3;\n"
          "    fork\n"
          "      begin\n"
          "        @(m[\"k\"]); $display(\"literal %0t\", $time);\n"
          "        @(m[s]); $display(\"variable %0t\", $time);\n"
          "      end\n"
          "      begin\n"
          "        @(m[\"\"]); $display(\"empty literal %0t\", $time);\n"
          "        @(m[none]); $display(\"empty variable %0t\", $time);\n"
          "      end\n"
          "      begin @(n[\"k\"][-1]); $display(\"row %0t\", $time); end\n"
          "    join_none\n"
          "    #1 -> m[s];\n"
          "    #1 -> m[\"k\"];\n"
          "    #1 -> m[none];\n"
          "    #1 -> m[\"\"];\n"
          "    #1 -> n[s][b];\n"
          "  end\n"
          "endmodule\n",
          f),
      "literal 1\nvariable 2\nempty literal 3\nempty variable 4\nrow 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, AnIndexIsCastToTheIndexTypeOfAnAssociativeArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  event aa [int], ub [byte unsigned], e1, e2, e3, e4;\n"
                 "  byte b = -1;\n"
                 "  longint wide = 64'h1_0000_0005, low = -1;\n"
                 "  bit [2:0] three = 7;\n"
                 "  int minus = -1;\n"
                 "  initial begin\n"
                 "    aa[-1] = e1; aa[5] = e2; aa[7] = e3; ub[255] = e4;\n"
                 "    fork\n"
                 "      repeat (2) begin\n"
                 "        @(aa[-1]); $display(\"minus %0t\", $time);\n"
                 "      end\n"
                 "      begin @(aa[5]); $display(\"five %0t\", $time); end\n"
                 "      begin @(aa[7]); $display(\"seven %0t\", $time); end\n"
                 "      begin @(ub[255]); $display(\"byte %0t\", $time); end\n"
                 "    join_none\n"
                 "    #1 -> aa[b];\n"
                 "    #1 -> aa[wide];\n"
                 "    #1 -> aa[three];\n"
                 "    #1 -> ub[minus];\n"
                 "    #1 -> aa[low];\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "minus 1\nfive 2\nseven 3\nbyte 4\nminus 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
