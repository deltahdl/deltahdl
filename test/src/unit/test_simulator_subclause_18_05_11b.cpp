#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(FunctionsInConstraintsRun, ALoopingFunctionCountsTheOnesOfItsArgument) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "  rand bit [9:0] v;\n"
      "  rand int length;\n"
      "  constraint C1 { length == count_ones(v); }\n"
      "  function int count_ones(bit [9:0] w);\n"
      "    int n;\n"
      "    for (n = 0; w != 0; w = w >> 1)\n"
      "      n += w & 1'b1;\n"
      "    return n;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int held = 0, ones = 0, varied = 0, first = -1;\n"
      "  initial begin\n"
      "    static C o = new;\n"
      "    repeat (32) begin\n"
      "      void'(o.randomize());\n"
      "      ones = 0;\n"
      "      for (int i = 0; i < 10; i++) if (o.v[i]) ones++;\n"
      "      if (o.length == ones) held++;\n"
      "      if (first < 0) first = ones;\n"
      "      else if (ones != first) varied = 1;\n"
      "    end\n"
      "    $display(\"%0d %0d\", held, varied);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "32 1\n");
}

TEST(FunctionsInConstraintsRun, TheArgumentIsSolvedFirstFromItsOwnSet) {
  SimFixture f;
  std::string out = RunCapture(
      "class C;\n"
      "  rand bit [4:0] x;\n"
      "  rand int y;\n"
      "  constraint C { x <= F(y); }\n"
      "  constraint D { y inside {2, 4, 8}; }\n"
      "  function int F(int a);\n"
      "    return 3 * a;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int held = 0, twos = 0, eights = 0;\n"
      "  initial begin\n"
      "    static C o = new;\n"
      "    repeat (600) begin\n"
      "      void'(o.randomize());\n"
      "      if (o.x <= 3 * o.y) held++;\n"
      "      if (o.y == 2) twos++;\n"
      "      if (o.y == 8) eights++;\n"
      "    end\n"
      "    $display(\"%0d %0d %0d\", held, twos > 130 && twos < 270,\n"
      "             eights > 130 && eights < 270);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "600 1 1\n");
}

std::string CallsLeavingZero(const std::string& members,
                             const std::string& items, const std::string& bit) {
  SimFixture f;
  return RunCapture(
      "class Sub;\n"
      "  rand bit y;\n"
      "  rand bit [7:0] x;\n"
      "endclass\n"
      "class C extends Sub;\n"
      "  " +
          members +
          "\n"
          "  constraint k { " +
          items +
          " }\n"
          "  function int top(bit v);\n"
          "    return v ? 255 : 0;\n"
          "  endfunction\n"
          "endclass\n"
          "module t;\n"
          "  int ok = 0, zeros = 0;\n"
          "  initial begin\n"
          "    static C o = new;\n"
          "    repeat (200) begin\n"
          "      if (o.randomize()) ok++;\n"
          "      if (!(" +
          bit +
          ")) zeros++;\n"
          "    end\n"
          "    $display(\"%0d %s\", ok, zeros > 50 && zeros < 150 ? "
          "\"half\" :\n"
          "             zeros < 20 ? \"few\" : \"other\");\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(FunctionsInConstraintsRun, AnArrayElementTakesItsPlaceInTheOrder) {
  EXPECT_EQ(CallsLeavingZero("rand bit b; rand bit [7:0] a[2];",
                             "a[0] <= top(b);", "o.b"),
            "200 half\n");
  EXPECT_EQ(CallsLeavingZero("rand bit a[2]; rand bit [7:0] w;",
                             "w <= top(a[1]);", "o.a[1]"),
            "200 half\n");
  EXPECT_EQ(CallsLeavingZero("rand bit [7:0] a[2];", "a[0] <= top(a[1] > 127);",
                             "o.a[1] > 127"),
            "200 half\n");
  EXPECT_EQ(CallsLeavingZero("rand bit b; rand bit [7:0] a[2];",
                             "a.sum() <= top(b);", "o.b"),
            "200 half\n");
}

TEST(FunctionsInConstraintsRun, AStructureMemberTakesItsPlaceInTheOrder) {
  EXPECT_EQ(CallsLeavingZero("rand bit b; rand struct { rand bit [7:0] w; } s;",
                             "s.w <= top(b);", "o.b"),
            "200 half\n");
  EXPECT_EQ(CallsLeavingZero("rand bit [7:0] w; rand struct { rand bit b; } s;",
                             "w <= top(s.b);", "o.s.b"),
            "200 half\n");
}

TEST(FunctionsInConstraintsRun, AContainedVariableTakesItsPlaceInTheOrder) {
  EXPECT_EQ(CallsLeavingZero("rand bit b; rand Sub s = new;", "s.x <= top(b);",
                             "o.b"),
            "200 half\n");
  EXPECT_EQ(CallsLeavingZero("rand bit [7:0] w; rand Sub s = new;",
                             "w <= top(s.y);", "o.s.y"),
            "200 half\n");
}

TEST(FunctionsInConstraintsRun, AVariableNamedThroughItsClassGoesFirst) {
  EXPECT_EQ(CallsLeavingZero("", "x <= top(this.y);", "o.y"), "200 half\n");
  EXPECT_EQ(CallsLeavingZero("", "x <= top(super.y);", "o.y"), "200 half\n");
  EXPECT_EQ(CallsLeavingZero("", "x <= top(Sub::y);", "o.y"), "200 half\n");
}

TEST(FunctionsInConstraintsRun, WhatIsNotPassedToTheFunctionHasNoOrder) {
  EXPECT_EQ(CallsLeavingZero("", "x <= (y ? 255 : 0);", "o.y"), "200 few\n");
  EXPECT_EQ(CallsLeavingZero("rand bit [7:0] a[1];",
                             "a.sum(y) with (y) <= 255; "
                             "a[0] <= (y ? 255 : 0);",
                             "o.y"),
            "200 few\n");
  EXPECT_EQ(CallsLeavingZero("rand bit d[];",
                             "d.size() == 1; x <= top(d.size() == 1); "
                             "x <= (d[0] ? 255 : 0);",
                             "o.d[0]"),
            "200 few\n");
  EXPECT_EQ(CallsLeavingZero("struct { struct { bit y; } in; } held = '{'{1}};",
                             "x <= top(held.in.y); x <= (y ? 255 : 0);", "o.y"),
            "200 few\n");
}

}  // namespace
