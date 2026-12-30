#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_constraint_places.h"

using namespace delta;

namespace {

const char* const kGuardedHead =
    "class D;\n"
    "  int x;\n"
    "endclass\n"
    "class C;\n"
    "  rand int x, y;\n"
    "  D a, b;\n";

TEST(ConstraintGuardsRun, ANullHandleInTheGuardFailsRandomize) {
  SimFixture f;
  std::string out = RunCapture(
      std::string(kGuardedHead) +
          "  constraint c1 { (x < y || a.x > b.x || a.x == 5) -> x + y == 10; "
          "}\n"
          "endclass\n"
          "module t;\n"
          "  initial begin\n"
          "    static C o = new;\n"
          "    static D b = new;\n"
          "    o.b = b;\n"
          "    $display(\"%0d\", o.randomize());\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_EQ(out, "0\n");
}

TEST(ConstraintGuardsRun, ATrueDisjunctSiftsTheNullHandleAway) {
  SimFixture f;
  std::string out = RunCapture(
      std::string(kGuardedHead) +
          "  constraint c1 { (x < y || a.x > b.x || a.x == 5) -> x + y == 10; "
          "}\n"
          "endclass\n"
          "module t;\n"
          "  int ok = 0, sums = 0, apart = 0;\n"
          "  initial begin\n"
          "    static C o = new;\n"
          "    static D a = new;\n"
          "    a.x = 5;\n"
          "    o.a = a;\n"
          "    repeat (32) begin\n"
          "      if (o.randomize()) ok++;\n"
          "      if (o.x + o.y == 10) sums++;\n"
          "      if (o.x >= o.y) apart++;\n"
          "    end\n"
          "    $display(\"%0d %0d %0d\", ok, sums, apart > 0);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_EQ(out, "32 32 1\n");
}

TEST(ConstraintGuardsRun, AFalseConjunctEliminatesTheConstraint) {
  SimFixture f;
  std::string out = RunCapture(
      std::string(kGuardedHead) +
          "  constraint c1 { (x < y && a.x > b.x && a.x == 5) -> x + y == 10; "
          "}\n"
          "endclass\n"
          "module t;\n"
          "  int ok = 0, sums = 0;\n"
          "  initial begin\n"
          "    static C o = new;\n"
          "    static D a = new;\n"
          "    a.x = 6;\n"
          "    o.a = a;\n"
          "    repeat (32) begin\n"
          "      if (o.randomize()) ok++;\n"
          "      if (o.x + o.y == 10) sums++;\n"
          "    end\n"
          "    $display(\"%0d %0d\", ok, sums);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_EQ(out, "32 0\n");
}

TEST(ConstraintGuardsRun, ARandomGuardGeneratesTheConditionalConstraint) {
  SimFixture f;
  std::string out = RunCapture(
      std::string(kGuardedHead) +
          "  constraint c1 { (x < y && a.x > b.x && a.x == 5) -> x + y == 10; "
          "}\n"
          "endclass\n"
          "module t;\n"
          "  int ok = 0, sums = 0;\n"
          "  initial begin\n"
          "    static C o = new;\n"
          "    static D a = new;\n"
          "    static D b = new;\n"
          "    a.x = 5;\n"
          "    b.x = 2;\n"
          "    o.a = a;\n"
          "    o.b = b;\n"
          "    repeat (32) begin\n"
          "      if (o.randomize() with { x < y; }) ok++;\n"
          "      if (o.x + o.y == 10) sums++;\n"
          "    end\n"
          "    $display(\"%0d %0d\", ok, sums);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_EQ(out, "32 32\n");
}

TEST(ConstraintGuardsRun, AnErrorNoOperandSiftsFailsRandomize) {
  SimFixture f;
  std::string out = RunCapture(
      std::string(kGuardedHead) +
          "  constraint c1 { (x < y && (a.x > b.x || a.x == 5)) -> x + y == "
          "10; }\n"
          "endclass\n"
          "module t;\n"
          "  initial begin\n"
          "    static C o = new;\n"
          "    static D a = new;\n"
          "    a.x = 8;\n"
          "    o.a = a;\n"
          "    $display(\"%0d\", o.randomize());\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_EQ(out, "0\n");
}

TEST(ConstraintGuardsRun, TheGuardedSortEliminatesTheTailsConstraint) {
  SimFixture f;
  std::string out = RunCapture(
      "class SList;\n"
      "  rand int n;\n"
      "  rand SList next;\n"
      "  constraint sort { if (next != null) n < next.n; }\n"
      "endclass\n"
      "module t;\n"
      "  int ok = 0, ordered = 0, above = 0;\n"
      "  initial begin\n"
      "    static SList head = new;\n"
      "    static SList second = new;\n"
      "    static SList tail = new;\n"
      "    head.next = second;\n"
      "    second.next = tail;\n"
      "    repeat (32) begin\n"
      "      if (head.randomize()) ok++;\n"
      "      if (head.n < second.n && second.n < tail.n) ordered++;\n"
      "      if (tail.n > 0) above++;\n"
      "    end\n"
      "    $display(\"%0d %0d %0d\", ok, ordered, above > 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "32 32 1\n");
}

TEST(ConstraintGuardsRun, EachPathToAHandleInAGuardIsFollowed) {
  EXPECT_EQ(CountHeld("class E; int v; endclass\n"
                      "class D; static E sh; E e; endclass\n"
                      "class C;\n"
                      "  typedef struct { int v; } s_t;\n"
                      "  rand bit [3:0] x, y, z;\n"
                      "  D a;\n"
                      "  s_t p;\n"
                      "  constraint c { (a.e.v == 0) -> x == 1;\n"
                      "    (D::sh.v == 0) -> y == 2; (p.v == 3) -> z == 5; }\n"
                      "endclass\n"
                      "module t;\n"
                      "  int ok;\n"
                      "  function automatic int other();\n"
                      "    D p = new;\n"
                      "    return p == null;\n"
                      "  endfunction\n"
                      "  initial begin\n"
                      "    static C o = new;\n"
                      "    o.a = new;\n"
                      "    o.a.e = new;\n"
                      "    D::sh = new;\n"
                      "    o.p.v = 3;\n"
                      "    void'(other());\n"
                      "    ok = o.randomize();\n"
                      "    $display(\"%0d %0d %0d %0d\", ok, o.x, o.y, o.z);\n"
                      "  end\n"
                      "endmodule\n"),
            "1 1 2 5\n");
}

const char* const kHeldPair =
    "class E; int v = 4; endclass\n"
    "class A;\n"
    "  typedef struct { int v; } s_t;\n"
    "  E e = new;\n"
    "  s_t p;\n"
    "endclass\n";

TEST(ConstraintGuardsRun, AMemberOfAStructureInAGuardIsNoHandle) {
  EXPECT_EQ(CountHeld(Tally(kHeldPair,
                            "  typedef struct { int v; } in_t;\n"
                            "  typedef struct { in_t q; } out_t;\n"
                            "  A a = new;\n"
                            "  out_t s;\n"
                            "  rand bit [3:0] x, y, z, w;\n"
                            "  constraint c { (this.a.p.v == 0) -> x == 1;\n"
                            "    (a.e.v == 4) -> y == 2;\n"
                            "    (a.p.v == 0) -> z == 3;\n"
                            "    (s.q.v == 0) -> w == 5; }\n",
                            "", "o.randomize()",
                            "o.x == 1 && o.y == 2 && o.z == 3 && o.w == 5")),
            "16\n");
}

TEST(ConstraintGuardsRun, ANullHandleAtTheHeadOfAPathFailsTheCall) {
  EXPECT_EQ(CountHeld(Tally(kHeldPair,
                            "  A a;\n"
                            "  rand bit [3:0] x;\n"
                            "  constraint c { (a.e.v == 4) -> x == 1; }\n",
                            "", "o.randomize() == 0", "1")),
            "16\n");
}

const char* const kFlag = "class N; bit v = 1; endclass\n";

TEST(ConstraintGuardsRun, AHandleInAnArgumentOfAGuardIsRead) {
  const std::string kRest =
      "  rand bit [3:0] x;\n"
      "  function bit f(bit b); return b; endfunction\n"
      "  constraint k { f(n.v) -> x == 1; }\n";
  EXPECT_EQ(CountHeld(Tally(kFlag, "  N n = new;\n" + kRest, "",
                            "o.randomize()", "o.x == 1")),
            "16\n");
  EXPECT_EQ(CountHeld(Tally(kFlag, "  N n;\n" + kRest, "", "o.randomize() == 0",
                            "1")),
            "16\n");
}

TEST(ConstraintGuardsRun, ANullHandleInAConcatenationFailsTheCall) {
  EXPECT_EQ(
      CountHeld(Tally(kFlag,
                      "  N n;\n"
                      "  rand bit [3:0] x;\n"
                      "  constraint k { ({n.v, 1'b1} == 3) -> x == 1; }\n",
                      "", "o.randomize() == 0", "1")),
      "16\n");
}

TEST(ConstraintGuardsRun, AReductionOperatorMayBeTheGuard) {
  EXPECT_EQ(Held("  rand bit [3:0] x;\n"
                 "  bit [3:0] s = 4'd2;\n"
                 "  constraint k { (|s) -> x == 1; }\n",
                 "o.x == 1"),
            "16\n");
}

TEST(ConstraintGuardsRun, AVariableOfAnInterfaceInstanceDecidesTheGuard) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("interface ifc;\n"
                 "  int x = 1;\n"
                 "endinterface\n"
                 "module m;\n"
                 "  ifc i();\n"
                 "  class C;\n"
                 "    rand bit [3:0] a;\n"
                 "    constraint c { if (i.x == 1) a == 3; else a == 4; }\n"
                 "  endclass\n"
                 "  C o = new;\n"
                 "  int ok;\n"
                 "  initial begin\n"
                 "    #1;\n"
                 "    ok = o.randomize();\n"
                 "    $display(\"%0d %0d\", ok, o.a);\n"
                 "    i.x = 2;\n"
                 "    ok = o.randomize();\n"
                 "    $display(\"%0d %0d\", ok, o.a);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 3\n1 4\n");
}

TEST(ConstraintGuardsRun, AStructureOfTheModuleInAGuardIsNoHandle) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  typedef struct { int v; } s_t;\n"
                 "  s_t s;\n"
                 "  class C;\n"
                 "    rand bit [3:0] a;\n"
                 "    constraint c { if (s.v == 0) a == 3; else a == 4; }\n"
                 "  endclass\n"
                 "  C o = new;\n"
                 "  int ok;\n"
                 "  initial begin\n"
                 "    s.v = 0;\n"
                 "    ok = o.randomize();\n"
                 "    $display(\"%0d %0d\", ok, o.a);\n"
                 "    s.v = 1;\n"
                 "    ok = o.randomize();\n"
                 "    $display(\"%0d %0d\", ok, o.a);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 3\n1 4\n");
}

}  // namespace
