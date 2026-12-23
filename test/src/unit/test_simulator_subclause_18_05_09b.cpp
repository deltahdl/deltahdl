#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_constraint_places.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string CountingSet(const std::string& order) {
  return "class B;\n"
         "  rand bit s;\n"
         "  rand bit [31:0] d;\n"
         "  constraint c { s -> d == 0; }\n" +
         order +
         "endclass\n"
         "module t;\n"
         "  int set = 0, wrong = 0;\n"
         "  initial begin\n"
         "    static B o = new;\n"
         "    repeat (512) begin\n"
         "      void'(o.randomize());\n"
         "      if (o.s) set++;\n"
         "      if (o.s && o.d != 0) wrong++;\n"
         "    end\n"
         "    $display(\"%0d %0d\", set > 200 && set < 312, wrong);\n"
         "  end\n"
         "endmodule\n";
}

TEST(VariableOrderingRun, TheUnorderedControlIsAsGoodAsNeverSet) {
  SimFixture f;
  std::string out = RunCapture(
      "class B;\n"
      "  rand bit s;\n"
      "  rand bit [31:0] d;\n"
      "  constraint c { s -> d == 0; }\n"
      "endclass\n"
      "module t;\n"
      "  int set = 0;\n"
      "  initial begin\n"
      "    static B o = new;\n"
      "    repeat (512) begin\n"
      "      void'(o.randomize());\n"
      "      if (o.s) set++;\n"
      "    end\n"
      "    $display(\"%0d\", set);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0\n");
}

TEST(VariableOrderingRun, TheOrderedControlIsSetHalfTheTime) {
  SimFixture f;
  std::string out =
      RunCapture(CountingSet("  constraint order { solve s before d; }\n"), f);
  EXPECT_EQ(out, "1 0\n");
}

TEST(VariableOrderingRun, AnOrderingNeverFailsTheSolve) {
  SimFixture f;
  std::string out = RunCapture(
      "class B;\n"
      "  rand bit [3:0] x;\n"
      "  rand bit [3:0] y;\n"
      "  constraint k { x == 0; x < y; }\n"
      "  constraint order { solve y before x; }\n"
      "endclass\n"
      "module t;\n"
      "  int held = 0;\n"
      "  initial begin\n"
      "    static B o = new;\n"
      "    repeat (64) begin\n"
      "      if (o.randomize() && o.x == 0 && o.y > 0) held++;\n"
      "    end\n"
      "    $display(\"%0d\", held);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "64\n");
}

std::string HeldUnderOrder(const std::string& order) {
  return "class B;\n"
         "  rand bit [3:0] x, y;\n"
         "  constraint k { " +
         order +
         " x == 1; y == x + 1; }\n"
         "endclass\n"
         "module t;\n"
         "  int ok = 0, held = 0;\n"
         "  initial begin\n"
         "    static B o = new;\n"
         "    repeat (64) begin\n"
         "      if (o.randomize()) ok++;\n"
         "      if (o.x == 1 && o.y == 2) held++;\n"
         "    end\n"
         "    $display(\"%0d %0d\", ok, held);\n"
         "  end\n"
         "endmodule\n";
}

TEST(VariableOrderingRun, AnUnorderedChainOfEqualitiesHolds) {
  SimFixture f;
  EXPECT_EQ(RunCapture(HeldUnderOrder(""), f), "64 64\n");
}

TEST(VariableOrderingRun, DISABLED_AnOrderingKeepsEveryEqualityOfTheChain) {
  SimFixture f;
  EXPECT_EQ(RunCapture(HeldUnderOrder("solve x before y;"), f), "64 64\n");
}

TEST(VariableOrderingRun, DISABLED_AReversedOrderingKeepsEveryEquality) {
  SimFixture f;
  EXPECT_EQ(RunCapture(HeldUnderOrder("solve y before x;"), f), "64 64\n");
}

TEST(VariableOrderingRun, AnOrderingKeepsTheRelationsOfBothSets) {
  EXPECT_EQ(Held("  rand bit [3:0] a, b, c;\n"
                 "  constraint k { a == c; b == (a ^ 4'd5); }\n"
                 "  constraint order { solve a, c before b; }\n",
                 "o.a == o.c && o.b == (o.a ^ 4'd5)"),
            "16\n");
}

TEST(VariableOrderingRun, AnOrderedVariableOfOneValueKeepsIt) {
  EXPECT_EQ(Held("  rand bit [3:0] x, y;\n"
                 "  constraint k { x == 1; solve x before y; }\n",
                 "o.x == 1"),
            "16\n");
  EXPECT_EQ(Held("  rand bit [3:0] x, y;\n"
                 "  constraint k { y == 2; solve x before y; }\n",
                 "o.y == 2"),
            "16\n");
  EXPECT_EQ(Held("  rand bit [3:0] x, y;\n"
                 "  constraint k { x == 1; y == 2; solve x before y; }\n",
                 "o.x == 1 && o.y == 2"),
            "16\n");
}

TEST(VariableOrderingRun, ACircularOrderingIsReported) {
  SimFixture f;
  RunCapture(
      "class C;\n"
      "  rand bit a, b;\n"
      "  constraint k { solve a before b; solve b before a; }\n"
      "endclass\n"
      "module t;\n"
      "  initial begin\n"
      "    static C o = new;\n"
      "    void'(o.randomize());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "circular dependency in solve...before variable ordering", 3, "18.5.9"));
}

TEST(VariableOrderingRun, AnErrorInAGuardFailsAnOrderedSolve) {
  EXPECT_EQ(CountHeld(Tally("class D; int v; endclass\n",
                            "  D h;\n"
                            "  rand bit a, b;\n"
                            "  constraint k { (h.v == 1) -> b == 1; }\n"
                            "  constraint order { solve a before b; }\n",
                            "", "o.randomize() == 0", "1")),
            "16\n");
}

TEST(VariableOrderingRun, AnOrderingLeavesTheOtherVariablesToTheirConstraints) {
  EXPECT_EQ(CountHeld("class C;\n"
                      "  rand real r, q;\n"
                      "  rand int off;\n"
                      "  rand bit s, d;\n"
                      "  constraint k { q dist {2.5 := 1}; d == !s; }\n"
                      "  constraint order { solve s before d; }\n"
                      "endclass\n"
                      "module t;\n"
                      "  int held = 0;\n"
                      "  initial begin\n"
                      "    static C o = new;\n"
                      "    o.off = 9;\n"
                      "    o.off.rand_mode(0);\n"
                      "    repeat (16)\n"
                      "      if (o.randomize() && o.q == 2.5 && o.off == 9 && "
                      "o.d == !o.s) held++;\n"
                      "    $display(\"%0d\", held);\n"
                      "  end\n"
                      "endmodule\n"),
            "16\n");
}

TEST(VariableOrderingRun, AnOrderingOverAnArrayElementNeverFailsTheSolve) {
  const std::string kDecls =
      "  rand bit [3:0] a[2], x;\n"
      "  constraint k { a[0] == 5; x == 9; }\n";
  EXPECT_EQ(Held(kDecls + "  constraint order { solve a[0] before x; }\n",
                 "o.a[0] == 5 && o.x == 9"),
            "16\n");
  EXPECT_EQ(Held(kDecls + "  constraint order { solve x before a[0]; }\n",
                 "o.a[0] == 5 && o.x == 9"),
            "16\n");
}

}  // namespace
