#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(StructureNamedInItselfSim, HandlesOfItsOwnClassEndIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  typedef struct {C c [2]; int i;} S;\n"
                       "  S s;\n"
                       "endclass\n"
                       "module top;\n"
                       "  C o;\n"
                       "  initial begin\n"
                       "    o = new;\n"
                       "    o.s.i = 3;\n"
                       "    $display(\"%0d\", o.s.i);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StructureNamedInItselfSim, DISABLED_AHandleOfItsOwnClassReachesTheObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  typedef struct { C c; int i; } S;\n"
                       "  S s;\n"
                       "endclass\n"
                       "module top;\n"
                       "  C o;\n"
                       "  initial begin\n"
                       "    o = new;\n"
                       "    o.s.i = 5;\n"
                       "    o.s.c = o;\n"
                       "    $display(\"%0d %0d\", o.s.i, o.s.c.s.i);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StructureNamedInItselfSim, AStructureOfTheSameNameOutsideIsAnother) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef struct { int i; } S;\n"
                       "module top;\n"
                       "  typedef struct { $unit::S s; int j; } S;\n"
                       "  S v;\n"
                       "  initial begin\n"
                       "    v.s.i = 3;\n"
                       "    v.j = 4;\n"
                       "    $display(\"%0d %0d\", v.s.i, v.j);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StructureNamedInItselfSim, DISABLED_AQueueOfItsOwnTypeStartsEmpty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct S;\n"
          "typedef struct { int i; S kids [$]; } S;\n"
          "module top;\n"
          "  S v, c;\n"
          "  initial begin\n"
          "    v.i = 1;\n"
          "    c.i = 7;\n"
          "    v.kids.push_back(c);\n"
          "    $display(\"%0d %0d %0d\", v.i, v.kids.size(), v.kids[0].i);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 7\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StructureNamedInItselfSim, DISABLED_ADynamicArrayOfItsOwnTypeStartsEmpty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct S;\n"
          "typedef struct { int i; S kids []; } S;\n"
          "module top;\n"
          "  S v;\n"
          "  initial begin\n"
          "    v.i = 1;\n"
          "    v.kids = new[2];\n"
          "    v.kids[1].i = 7;\n"
          "    $display(\"%0d %0d %0d\", v.i, v.kids.size(), v.kids[1].i);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 2 7\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StructureNamedInItselfSim,
     DISABLED_AnAssociativeArrayOfItsOwnTypeStartsEmpty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef struct S;\n"
          "typedef struct { int i; S kids [int]; } S;\n"
          "module top;\n"
          "  S v, c;\n"
          "  initial begin\n"
          "    v.i = 1;\n"
          "    c.i = 7;\n"
          "    v.kids[3] = c;\n"
          "    $display(\"%0d %0d %0d\", v.i, v.kids.num(), v.kids[3].i);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 7\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StructureNamedInItselfSim, AValueArgumentNotGivenIsItsDefault) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class V #(int N = 1, int M = 2);\n"
                       "  typedef logic [N+M-1:0] B;\n"
                       "endclass\n"
                       "module top;\n"
                       "  typedef V#(.M(3))::B t;\n"
                       "  typedef V#(3)::B u;\n"
                       "  t v;\n"
                       "  u w;\n"
                       "  initial $display(\"%0d %0d\", $bits(v), $bits(w));\n"
                       "endmodule\n",
                       f),
            "4 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(StructureNamedInItselfSim,
     DISABLED_ATypedefOfANestedClassTakesTheClasssConstant) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class O #(int W = 2);\n"
                       "  class N;\n"
                       "    localparam int M = 3;\n"
                       "    typedef logic [M-1:0] t;\n"
                       "  endclass\n"
                       "endclass\n"
                       "module top;\n"
                       "  typedef O#(4)::N::t u;\n"
                       "  u v;\n"
                       "  initial $display(\"%0d\", $bits(v));\n"
                       "endmodule\n",
                       f),
            "3\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
