#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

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

TEST(NamedEventSim, AnEventGivenInAnyFormIsTheCallersEvent) {
  for (const std::string_view kDirection : {"input", "inout", "ref"}) {
    for (const std::string_view kActual :
         {"mine", "h.ev", "C::sv", "s.ev", "ea[1]", "q[0]", "pk::ev", "u.ev"}) {
      const std::string kSrc = std::format(
          "class C; event ev; static event sv; endclass\n"
          "package pk; event ev; endpackage\n"
          "module sub; event ev; endmodule\n"
          "module t;\n"
          "  typedef struct {{ int n; event ev; }} S;\n"
          "  sub u();\n"
          "  C h = new; S s; event ea [2]; event q [$]; event mine, held;\n"
          "  task automatic fire({0} event e); -> e; endtask\n"
          "  task automatic keep({0} event e); #1; endtask\n"
          "  task automatic waits({0} event e);\n"
          "    @e $display(\"in %0d\", $time);\n"
          "  endtask\n"
          "  initial begin\n"
          "    q.push_back(held);\n"
          "    fork @({1}) $display(\"out %0d\", $time); #1 fire({1}); join\n"
          "    fork waits({1}); #1 {2}; join\n"
          "    fork\n"
          "      @({1}) $display(\"kept %0d\", $time);\n"
          "      begin keep({1}); #1 fire({1}); end\n"
          "    join\n"
          "  end\n"
          "endmodule\n",
          kDirection, kActual,
          kActual.contains("::") ? std::format("fire({})", kActual)
                                 : std::format("-> {}", kActual));
      SimFixture f;
      EXPECT_EQ(RunCapture(kSrc, f), "out 1\nin 2\nkept 4\n") << kSrc;
      EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
    }
  }
}

TEST(NamedEventSim, AnotherEventOrNullGivenToAFormalIsHandedBack) {
  for (const std::string_view kDirection : {"inout", "output", "ref"}) {
    for (const std::string_view kActual :
         {"mine", "local_ev", "s.ev", "q[0]"}) {
      const std::string kSrc = std::format(
          "module t;\n"
          "  typedef struct {{ int n; event ev; }} S;\n"
          "  S s; event q [$]; event mine, a, b;\n"
          "  task automatic give({0} event e);\n"
          "    begin int k; k = 1; e = b; end\n"
          "  endtask\n"
          "  task automatic drop({0} event e);\n"
          "    begin int k; k = 1; e = null; end\n"
          "  endtask\n"
          "  initial begin\n"
          "    event local_ev;\n"
          "    q.push_back(a);\n"
          "    give({1});\n"
          "    fork @({1}) $display(\"%0d\", $time); #1 -> b; join\n"
          "    drop({1});\n"
          "    $display(\"%0d %0d\", {1} == null, b == null);\n"
          "  end\n"
          "endmodule\n",
          kDirection, kActual);
      SimFixture f;
      EXPECT_EQ(RunCapture(kSrc, f), "1\n1 0\n") << kSrc;
      EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
    }
  }
}

TEST(NamedEventSim, AnInputFormalGivenAnotherEventLeavesTheCallersAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  event a, b;\n"
                       "  task automatic forget(event e);\n"
                       "    e = null; $display(\"%0d\", e == null);\n"
                       "  endtask\n"
                       "  task automatic other(event e);\n"
                       "    e = b; $display(\"%0d\", e == b);\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    forget(a); other(a);\n"
                       "    $display(\"%0d %0d\", a == null, a == b);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n1\n0 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, AnEventThatNoVariableNamesIsGivenOnce) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  event a, q [$];\n"
                 "  int i, calls;\n"
                 "  function automatic event pick();\n"
                 "    calls++; return a;\n"
                 "  endfunction\n"
                 "  task automatic fire(event e);\n"
                 "    $display(\"%0d\", e == null); -> e;\n"
                 "  endtask\n"
                 "  initial begin\n"
                 "    q.push_back(a);\n"
                 "    fork @a $display(\"woke %0d\", $time); #1 fire(pick()); "
                 "join\n"
                 "    fork @a $display(\"woke %0d\", $time); #1 fire(q[i++]); "
                 "join\n"
                 "    $display(\"%0d %0d\", calls, i);\n"
                 "    fire(null); fire(q[i++]); $display(\"%0d\", i);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0\nwoke 1\n0\nwoke 2\n1 1\n1\n1\n2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, APropertyGivenBareIsNotTheModulesEventOfItsName) {
  for (const std::string_view kDirection : {"input", "inout", "ref"}) {
    const std::string kSrc = std::format(
        "class C;\n"
        "  event e;\n"
        "  task automatic poke({} event x); -> x; endtask\n"
        "  task run(); poke(e); endtask\n"
        "endclass\n"
        "module t;\n"
        "  event e;\n"
        "  C c = new;\n"
        "  initial begin\n"
        "    fork @(c.e) $display(\"own %0d\", $time); #1 c.run(); join\n"
        "    $display(\"%0d\", e.triggered);\n"
        "    fork @e $display(\"module %0d\", $time); #1 -> e; join\n"
        "  end\n"
        "endmodule\n",
        kDirection);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), "own 1\n0\nmodule 2\n") << kSrc;
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
  }
}

TEST(NamedEventSim, AFormalsTriggeredStateIsNotTheModulesEventOfItsName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; event ev; endclass\n"
                       "module t;\n"
                       "  event e; C h = new;\n"
                       "  task automatic now(event e);\n"
                       "    -> e; $display(\"%0d %0d\", e.triggered, "
                       "e.triggered());\n"
                       "  endtask\n"
                       "  task automatic later(event e); ->> e; endtask\n"
                       "  initial begin\n"
                       "    now(h.ev); $display(\"%0d\", e.triggered);\n"
                       "    #1 fork @(h.ev); later(h.ev); join\n"
                       "    $display(\"%0d %0d\", h.ev.triggered, "
                       "e.triggered);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1\n0\n1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NamedEventSim, AnArrayOfEventsPassedByReferenceKeepsItsElements) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  event d [];\n"
                       "  task automatic fire(ref event e [], input int i);\n"
                       "    -> e[i];\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    d = new[2];\n"
                       "    fork\n"
                       "      @(d[0]) $display(\"0 at %0d\", $time);\n"
                       "      @(d[1]) $display(\"1 at %0d\", $time);\n"
                       "      begin #1 fire(d, 1); #1 fire(d, 0); end\n"
                       "    join\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 at 1\n0 at 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
