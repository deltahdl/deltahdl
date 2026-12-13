#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_severity_reports.h"

using namespace delta;

namespace {

TEST(ProceduralConcurrentAssertionSim, FalseBooleanPropertyFailsAtTheEdge) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  logic clk = 0;\n"
                             "  logic a = 0;\n"
                             "  always @(posedge clk) assert property (a);\n"
                             "  initial #1 clk = 1;\n"
                             "endmodule\n"),
            "ERROR: Assertion failed.\n");
}

TEST(ProceduralConcurrentAssertionSim, TrueBooleanPropertyReportsNothing) {
  EXPECT_EQ(ReportedMessages("module t;\n"
                             "  logic clk = 0;\n"
                             "  logic a = 1;\n"
                             "  always @(posedge clk) assert property (a);\n"
                             "  initial #1 clk = 1;\n"
                             "endmodule\n"),
            "");
}

TEST(ProceduralConcurrentAssertionSim, PropertyIsEvaluatedInTheObservedRegion) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic clk = 0;\n"
      "  int v = 0;\n"
      "  int saw = 99;\n"
      "  function int peek();\n"
      "    return v;\n"
      "  endfunction\n"
      "  always @(posedge clk) assert property (peek() == 1) saw = 1;\n"
      "  else saw = 0;\n"
      "  always @(posedge clk) v = 1;\n"
      "  initial #5 clk = 1;\n"
      "endmodule\n",
      f, "saw");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ProceduralConcurrentAssertionSim,
     PropertyStillFailsOnWhatTheTickCannotSee) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic clk = 0;\n"
      "  int v = 0;\n"
      "  int saw = 99;\n"
      "  function int peek();\n"
      "    return v;\n"
      "  endfunction\n"
      "  always @(posedge clk) assert property (peek() == 1) saw = 1;\n"
      "  else saw = 0;\n"
      "  initial begin\n"
      "    #5 clk = 1;\n"
      "    #5 v = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "saw");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(ProceduralConcurrentAssertionSim, StaticFormReadsTheSameValueAtTheEdge) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic clk = 0;\n"
      "  int v = 0;\n"
      "  int saw = 99;\n"
      "  function int peek();\n"
      "    return v;\n"
      "  endfunction\n"
      "  assert property (@(posedge clk) peek() == 1) saw = 1;\n"
      "  else saw = 0;\n"
      "  always @(posedge clk) v = 1;\n"
      "  initial #5 clk = 1;\n"
      "endmodule\n",
      f, "saw");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

}  // namespace
