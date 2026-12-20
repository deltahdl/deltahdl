#include <gtest/gtest.h>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_lower_run.h"
#include "simulator/lowerer.h"

namespace {

TEST(IpcSync, MergedTriggerUnblocksAliasWaiter) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event a, b;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    a = b;\n"
      "    fork\n"
      "      begin @b; result = 10; end\n"
      "      begin #1 -> a; end\n"
      "    join\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 10u);
}

TEST(IpcSync, MergedTriggerUnblocksOriginalWaiter) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event a, b;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    a = b;\n"
      "    fork\n"
      "      begin @a; result = 20; end\n"
      "      begin #1 -> b; end\n"
      "    join\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 20u);
}

TEST(IpcSync, MergedViaDeclarationInitializerUnblocksWaiter) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event a;\n"
      "  event b = a;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    fork\n"
      "      begin @b; result = 42; end\n"
      "      begin #1 -> a; end\n"
      "    join\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(IpcSync, ProcessBlockedBeforeMergeDoesNotUnblock) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event E1, E2;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    fork\n"
      "      begin @E2; result = 1; end\n"
      "      begin E2 = E1; -> E2; end\n"
      "    join_any\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(IpcSync, MergedTriggerWakesAllAliasWaiters) {
  LowerFixture f;
  auto [r1, r2] = RunModuleTwoVars(f,
                                   "module t;\n"
                                   "  event a, b, c;\n"
                                   "  logic [31:0] r1, r2;\n"
                                   "  initial begin\n"
                                   "    r1 = 0; r2 = 0;\n"
                                   "    a = c;\n"
                                   "    b = a;\n"
                                   "    fork\n"
                                   "      begin @a; r1 = 1; end\n"
                                   "      begin @b; r2 = 1; end\n"
                                   "      begin #1 -> c; end\n"
                                   "    join\n"
                                   "    #1 $finish;\n"
                                   "  end\n"
                                   "endmodule\n",
                                   "r1", "r2");
  EXPECT_EQ(r1, 1u);
  EXPECT_EQ(r2, 1u);
}

TEST(IpcSync, MergedEventTriggeredStateShared) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event a, b;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    a = b;\n"
      "    -> a;\n"
      "    wait(b.triggered);\n"
      "    result = 55;\n"
      "  end\n"
      "  initial #1 $finish;\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 55u);
}

TEST(NamedEventSim, EventOutputFormalHandsTheMergedEventBack) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event e, f;\n"
      "  int at;\n"
      "  task getev(output event ev); ev = e; endtask\n"
      "  initial begin\n"
      "    getev(f);\n"
      "    fork\n"
      "      begin @f; at = $time; end\n"
      "      #2 -> e;\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f, "at");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(NamedEventSim, AnEventPushedIntoAClasssQueueIsMergedWithItsElement) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event e, f;\n"
      "  class C;\n"
      "    static event q[$];\n"
      "    event p[$];\n"
      "    static task fire(int i); -> q[i]; endtask\n"
      "  endclass\n"
      "  C h;\n"
      "  int hits;\n"
      "  initial begin\n"
      "    h = new;\n"
      "    C::q.push_back(f);\n"
      "    C::q.push_front(e);\n"
      "    h.p.insert(0, f);\n"
      "    #10 C::fire(0);\n"
      "    #10 C::fire(1);\n"
      "    #10 -> h.p[0];\n"
      "    #10 -> e;\n"
      "  end\n"
      "  initial begin @e; hits += $time == 10 ? 1 : 0; end\n"
      "  initial begin\n"
      "    @f; hits += $time == 20 ? 10 : 0;\n"
      "    @f; hits += $time == 30 ? 100 : 0;\n"
      "  end\n"
      "  initial begin\n"
      "    #35 @(C::q[0]); hits += $time == 40 ? 1000 : 0;\n"
      "  end\n"
      "  initial #50 $finish;\n"
      "endmodule\n",
      f, "hits");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1111u);
}

}  // namespace
