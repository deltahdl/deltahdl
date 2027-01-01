#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(DissimilarNetTypePortConnectionSimulation,
     ValuePropagatesThroughPortWhenInternalDominates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(output wand a);\n"
      "  assign a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(DissimilarNetTypePortConnectionSimulation,
     ValuePropagatesThroughPortWhenExternalDominates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(output wire a);\n"
      "  assign a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wand w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(DissimilarNetTypePortConnectionSimulation,
     ValuePropagatesWhenNeitherNetDominatesExternalUsed) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(output wand a);\n"
      "  assign a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  trireg w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(DissimilarNetTypePortConnectionSimulation,
     TriregDominatingPortPropagatesValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(output trireg a);\n"
      "  assign a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(DissimilarNetTypePortConnectionSimulation,
     InoutPortDissimilarNetTypesPropagatesValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(inout wand a);\n"
      "  assign a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  child u(.a(w));\n"
      "endmodule\n",
      f, "w");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(DissimilarNetTypePortConnectionSimulation,
     InputPortDissimilarNetTypesPropagatesValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input wand a, output wire b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  wire r;\n"
      "  assign w = 1'b1;\n"
      "  child u(.a(w), .b(r));\n"
      "endmodule\n",
      f, "r");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(GenerateBlockInoutConnectionSim, AnInoutReachesTheNetItsBlockDeclares) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(inout wire p);\n"
                       "  assign p = 1'b1;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  if (1) begin : g\n"
                       "    wire n;\n"
                       "    child c(.p(n));\n"
                       "  end\n"
                       "  initial #1 $display(\"g.n %b\", g.n);\n"
                       "endmodule\n",
                       f),
            "g.n 1\n");
}

TEST(GenerateBlockInoutConnectionSim, TheBlocksNetStandsOverTheModules) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(inout wire p);\n"
                       "  assign p = 1'b1;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  wire n;\n"
                       "  if (1) begin : g\n"
                       "    wire n;\n"
                       "    child c(.p(n));\n"
                       "  end\n"
                       "  initial #1 $display(\"g.n %b n %b\", g.n, n);\n"
                       "endmodule\n",
                       f),
            "g.n 1 n z\n");
}

TEST(GenerateBlockInoutConnectionSim, ANameTheBlockLacksIsTheModulesNet) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child(inout wire p);\n"
                       "  assign p = 1'b1;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  wire n;\n"
                       "  if (1) begin : g\n"
                       "    wire m;\n"
                       "    child c(.p(n));\n"
                       "  end\n"
                       "  initial #1 $display(\"n %b\", n);\n"
                       "endmodule\n",
                       f),
            "n 1\n");
}

TEST(CollapsedNetDelayRun, TheDominatingExternalNetsDelayApplies) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c(inout wire p);\nendmodule\n"
                       "module t;\n  wand #5 w;\n  logic d = 0;\n"
                       "  assign w = d;\n  c u(w);\n"
                       "  initial begin\n    #10 d = 1;\n"
                       "    #2 $display(\"%b\", w);\n"
                       "    #4 $display(\"%b\", w);\n  end\nendmodule\n",
                       f),
            "0\n1\n");
}

TEST(CollapsedNetDelayRun, DISABLED_TheDominatingInternalNetsDelayApplies) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c(p);\n  inout p;\n  wand #5 p;\nendmodule\n"
                       "module t;\n  wire #1 w;\n  logic d = 0;\n"
                       "  assign w = d;\n  c u(w);\n"
                       "  initial begin\n    #10 d = 1;\n"
                       "    #2 $display(\"%b\", w);\n"
                       "    #4 $display(\"%b\", w);\n  end\nendmodule\n",
                       f),
            "0\n1\n");
}

TEST(CollapsedNetDelayRun, DISABLED_ADominatingTriregKeepsItsChargeStrength) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module c(p);\n  inout p;\n  trireg (small) p;\nendmodule\n"
                 "module t;\n  wire w;\n  logic d = 1, en = 1;\n"
                 "  assign w = en ? d : 1'bz;\n  c u(w);\n"
                 "  initial begin\n    #5 en = 0;\n"
                 "    #1 $display(\"%v\", w);\n  end\nendmodule\n",
                 f),
      "Sm1\n");
}

TEST(CollapsedNetDelayRun, AnUnconnectedTriregKeepsItsChargeStrength) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n  trireg (small) w;\n  logic d = 1, en = 1;\n"
                 "  assign w = en ? d : 1'bz;\n"
                 "  initial begin\n    #5 en = 0;\n"
                 "    #1 $display(\"%v\", w);\n  end\nendmodule\n",
                 f),
      "Sm1\n");
}

TEST(DissimilarNetTypePortConnectionSimulation,
     APortPassedOnTakesTheDominatingType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module a(inout wand w);
  assign w = 1;
  initial #1 $write("%b ", w);
endmodule
module mida(inout wire w);
  assign w = 0;
  a u(.w(w));
  initial #2 $write("%b ", w);
endmodule
module o(inout wor w);
  assign w = 1;
  initial #4 $write("%b ", w);
endmodule
module mido(inout w);
  assign w = 0;
  o u(.w(w));
  initial #5 $write("%b ", w);
endmodule
module n(inout wand w);
  assign w = 1;
  initial #7 $write("%b ", w);
endmodule
module midn(w);
  inout w;
  wire w;
  assign w = 0;
  n u(.w(w));
  initial #8 $write("%b ", w);
endmodule
module t;
  wire p, q, r;
  mida m(.w(p));
  mido k(.w(q));
  midn h(.w(r));
  initial begin
    #3 $display("%b", p);
    #3 $display("%b", q);
    #3 $display("%b", r);
  end
endmodule
)",
                       f),
            "0 0 0\n1 1 1\n0 0 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
