#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string Design(const std::string& body) {
  return "class Bus;\n"
         "  rand bit [15:0] addr;\n"
         "  rand bit [31:0] data;\n"
         "  constraint word_align { addr[1:0] == 2'b0; }\n"
         "endclass\n"
         "typedef enum {low, mid, high} AddrType;\n"
         "class MyBus extends Bus;\n"
         "  rand AddrType atype;\n"
         "  constraint addr_range {\n"
         "    (atype == low) -> addr inside { [0 : 15] };\n"
         "    (atype == mid) -> addr inside { [16 : 127] };\n"
         "    (atype == high) -> addr inside { [128 : 255] };\n"
         "  }\n"
         "endclass\n"
         "class PowerOfTwo;\n"
         "  rand bit [4:0] n;\n"
         "  rand bit [31:0] d;\n"
         "  constraint shifted { d == 1 << n; }\n"
         "endclass\n"
         "module t;\n"
         "  function bit in_range(MyBus b);\n"
         "    case (b.atype)\n"
         "      low: in_range = b.addr <= 15;\n"
         "      mid: in_range = b.addr >= 16 && b.addr <= 127;\n"
         "      high: in_range = b.addr >= 128 && b.addr <= 255;\n"
         "      default: in_range = 0;\n"
         "    endcase\n"
         "  endfunction\n"
         "  initial begin\n"
         "    static Bus bus = new;\n"
         "    static MyBus mybus = new;\n"
         "    static PowerOfTwo p2 = new;\n"
         "    static int ok = 0, aligned = 0, ranged = 0, met = 0;\n" +
         body +
         "  end\n"
         "endmodule\n";
}

TEST(ConstrainedRandomConcepts, TheObjectAndItsExtensionMeetAllConstraints) {
  SimFixture f;
  std::string out = RunCapture(
      Design("    repeat (50) begin\n"
             "      if (bus.randomize() == 1) ok++;\n"
             "      if (bus.addr[1:0] == 2'b0) aligned++;\n"
             "    end\n"
             "    $display(\"%0d %0d\", ok, aligned);\n"
             "    ok = 0; aligned = 0;\n"
             "    repeat (30) begin\n"
             "      if (mybus.randomize() == 1) ok++;\n"
             "      if (mybus.addr[1:0] == 2'b0) aligned++;\n"
             "      if (in_range(mybus)) ranged++;\n"
             "    end\n"
             "    $display(\"%0d %0d %0d\", ok, aligned, ranged);\n"),
      f);
  EXPECT_EQ(out, "50 50\n30 30 30\n");
}

TEST(ConstrainedRandomConcepts, InLineConstraintsAndAlgebraAreSolved) {
  SimFixture f;
  std::string out = RunCapture(
      Design("    ok = mybus.randomize() with {atype == low;};\n"
             "    met += ok && mybus.atype == low && mybus.addr <= 15 && "
             "mybus.addr[1:0] == 0;\n"
             "    ok = mybus.randomize() with {10 <= addr && addr <= 20;};\n"
             "    met += ok && mybus.addr >= 10 && mybus.addr <= 20 && "
             "mybus.addr[1:0] == 0;\n"
             "    ok = mybus.randomize() with {(data & (data - 1)) == 0;};\n"
             "    met += ok && (mybus.data & (mybus.data - 1)) == 0;\n"
             "    ok = 0;\n"
             "    repeat (10) if (p2.randomize() == 1 && p2.d == (1 << p2.n)) "
             "ok++;\n"
             "    $display(\"%0d %0d\", met, ok);\n"),
      f);
  EXPECT_EQ(out, "3 10\n");
}

TEST(ConstrainedRandomConcepts, TheExerciseBusTaskMeetsItsConstraints) {
  SimFixture f;
  std::string out = RunCapture(
      "class Bus;\n"
      "  rand bit [15:0] addr;\n"
      "  rand bit [31:0] data;\n"
      "  constraint word_align { addr[1:0] == 2'b0; }\n"
      "endclass\n"
      "typedef enum {low, mid, high} AddrType;\n"
      "class MyBus extends Bus;\n"
      "  rand AddrType atype;\n"
      "  constraint addr_range {\n"
      "    (atype == low) -> addr inside { [0 : 15] };\n"
      "    (atype == mid) -> addr inside { [16 : 127] };\n"
      "    (atype == high) -> addr inside { [128 : 255] };\n"
      "  }\n"
      "endclass\n"
      "module t;\n"
      "  task exercise_bus(MyBus bus, output int met);\n"
      "    int res;\n"
      "    met = 0;\n"
      "    res = bus.randomize() with {atype == low;};\n"
      "    $display(\"%0d %0d %0d %0d\", res, bus.atype == low, "
      "bus.addr <= 15, bus.addr[1:0] == 0);\n"
      "    met += res && bus.atype == low && bus.addr <= 15 && "
      "bus.addr[1:0] == 0;\n"
      "    res = bus.randomize() with {10 <= addr && addr <= 20;};\n"
      "    $display(\"%0d %0d %0d\", res, bus.addr >= 10 && bus.addr <= 20, "
      "bus.addr[1:0] == 0);\n"
      "    met += res && bus.addr >= 10 && bus.addr <= 20 && "
      "bus.addr[1:0] == 0;\n"
      "    res = bus.randomize() with {(data & (data - 1)) == 0;};\n"
      "    $display(\"%0d %0d\", res, (bus.data & (bus.data - 1)) == 0);\n"
      "    met += res && (bus.data & (bus.data - 1)) == 0;\n"
      "  endtask\n"
      "  initial begin\n"
      "    static MyBus mybus = new;\n"
      "    int met;\n"
      "    exercise_bus(mybus, met);\n"
      "    $display(\"met %0d\", met);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1 1 1\n1 1 1\n1 1\nmet 3\n");
}

TEST(ConstrainedRandomConcepts, ConstraintModeDisablesANamedBlock) {
  SimFixture f;
  std::string out = RunCapture(
      Design("    mybus.word_align.constraint_mode(0);\n"
             "    ok = mybus.randomize() with {addr[0] || addr[1];};\n"
             "    $display(\"%0d %0d\", ok, mybus.addr[1:0] != 0);\n"
             "    mybus.word_align.constraint_mode(1);\n"
             "    ok = mybus.randomize();\n"
             "    $display(\"%0d %0d\", ok, mybus.addr[1:0] == 0);\n"),
      f);
  EXPECT_EQ(out, "1 1\n1 1\n");
}

std::string Solves(const std::string& decls, const std::string& holds,
                   const std::string& with = "") {
  SimFixture f;
  return RunCapture(
      "class Leaf;\n"
      "  bit up = 1;\n"
      "  rand int v, w;\n"
      "  constraint l { up -> v < w; }\n"
      "endclass\n"
      "class C;\n" +
          decls + "  function bit ok();\n" + holds +
          "    return 1;\n"
          "  endfunction\n"
          "endclass\n"
          "module t;\n"
          "  int got, solved = 0, met = 0;\n"
          "  initial begin\n"
          "    static C o = new;\n"
          "    repeat (4) begin\n"
          "      got = o.randomize()" +
          with +
          ";\n"
          "      if (got == 1) solved++;\n"
          "      if (o.ok()) met++;\n"
          "    end\n"
          "    $display(\"%0d %0d\", solved, met);\n"
          "  end\n"
          "endmodule\n",
      f);
}

const char* const kElementsRise =
    "    foreach (A[k]) if (k > 0 && A[k] <= A[k - 1]) return 0;\n";

const char* const kTwelve =
    "  bit on = 1;\n"
    "  rand int x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11;\n";

std::string Neighbours(const std::string& before, const std::string& after) {
  std::string out;
  for (int i = 0; i < 11; ++i) {
    out += before;
    out += "x" + std::to_string(i) + " < x" + std::to_string(i + 1);
    out += after;
  }
  return out;
}

std::string TwelveRise() { return Neighbours("    if (!(", ")) return 0;\n"); }

TEST(SolverFindsASolution, AGuardOverTheSizeLeavesALongChainSolvable) {
  const std::string kChain =
      "  constraint s { A.size inside {[14:16]}; }\n"
      "  constraint c { foreach (A[k]) (k < A.size - 1) -> A[k + 1] > A[k]; "
      "}\n";
  const std::string kHolds =
      "    if (A.size() < 14 || A.size() > 16) return 0;\n" +
      std::string(kElementsRise);
  EXPECT_EQ(Solves("  rand int A[];\n" + kChain, kHolds), "4 4\n");
  EXPECT_EQ(Solves("  rand int A[$];\n" + kChain, kHolds), "4 4\n");
}

TEST(SolverFindsASolution, AGuardOverTheIndexLeavesALongChainSolvable) {
  EXPECT_EQ(Solves("  rand int A[16];\n"
                   "  constraint c { foreach (A[k]) (k > 0) -> A[k] > A[k - "
                   "1]; }\n",
                   kElementsRise),
            "4 4\n");
}

TEST(SolverFindsASolution, AGuardOverAStateVariableLeavesALongChainSolvable) {
  EXPECT_EQ(Solves("  rand int A[16];\n"
                   "  int n = 15;\n"
                   "  constraint c { foreach (A[k]) (k < n) -> A[k + 1] > "
                   "A[k]; }\n",
                   kElementsRise),
            "4 4\n");
}

TEST(SolverFindsASolution, AConjunctionLeavesALongChainSolvable) {
  EXPECT_EQ(
      Solves("  rand int A[16];\n"
             "  constraint c { foreach (A[k]) (k < 15) -> (A[k + 1] > "
             "A[k] && A[k] >= 0); }\n",
             std::string(kElementsRise) + "    if (A[0] < 0) return 0;\n"),
      "4 4\n");
  std::string joined = Neighbours("", " && ");
  joined.resize(joined.size() - 4);
  EXPECT_EQ(
      Solves(kTwelve + ("  constraint c { " + joined + "; }\n"), TwelveRise()),
      "4 4\n");
}

TEST(SolverFindsASolution, ImplicationsOutsideAForeachLeaveAChainSolvable) {
  const std::string kChain = Neighbours("on -> ", "; ");
  EXPECT_EQ(
      Solves(kTwelve + ("  constraint c { " + kChain + "}\n"), TwelveRise()),
      "4 4\n");
  EXPECT_EQ(Solves(kTwelve, TwelveRise(), " with { " + kChain + "}"), "4 4\n");
}

TEST(SolverFindsASolution, SoftImplicationsLeaveAChainSolvable) {
  EXPECT_EQ(Solves(kTwelve + ("  constraint c { " +
                              Neighbours("soft on -> ", "; ") + "}\n"),
                   TwelveRise()),
            "4 4\n");
}

TEST(SolverFindsASolution, AChainThroughAnotherObjectIsSolvable) {
  const std::string kMember =
      "  rand Leaf leaf;\n"
      "  function new(); leaf = new; endfunction\n";
  const std::string kHolds = TwelveRise() +
                             "    if (leaf.v <= x5 || leaf.v >= x6) return 0;\n"
                             "    if (leaf.v >= leaf.w) return 0;\n";
  const std::string kChain = Neighbours("on -> ", "; ");
  EXPECT_EQ(Solves(kTwelve + kMember + "  constraint c { " + kChain +
                       "on -> x5 < leaf.v; on -> leaf.v < x6; }\n",
                   kHolds),
            "4 4\n");
  EXPECT_EQ(Solves(kTwelve + kMember + "  constraint c { " + kChain +
                       "x5 < leaf.v && leaf.v < x6; }\n",
                   kHolds),
            "4 4\n");
}

TEST(SolverFindsASolution, ARandomAntecedentBesideAChainStillGoverns) {
  EXPECT_EQ(Solves("  rand int A[16];\n"
                   "  rand bit go;\n"
                   "  rand int y;\n"
                   "  constraint g { go -> y < 100; }\n"
                   "  constraint c { foreach (A[k]) (k > 0) -> A[k] > A[k - "
                   "1]; }\n",
                   std::string(kElementsRise) +
                       "    if (go && y >= 100) return 0;\n"),
            "4 4\n");
}

TEST(SolverFindsASolution, AGuardedChainWithNoSolutionFails) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  rand bit A[3];\n"
                       "  constraint c { foreach (A[k]) (k > 0) -> A[k] > A[k "
                       "- 1]; }\n"
                       "endclass\n"
                       "module t;\n"
                       "  int got;\n"
                       "  initial begin\n"
                       "    static C o = new;\n"
                       "    o.A[0] = 1;\n"
                       "    o.A[2] = 1;\n"
                       "    got = o.randomize();\n"
                       "    $display(\"%0d %b%b%b\", got, o.A[0], o.A[1], "
                       "o.A[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 101\n");
}

TEST(SolverFindsASolution, ASumOfProductsIsSolved) {
  EXPECT_EQ(Solves("  rand bit [1:0] a, b;\n"
                   "  constraint c { 2 * a + 3 * b == 5; }\n",
                   "    if (!(a == 1 && b == 1)) return 0;\n"),
            "4 4\n");
}

TEST(SolverFindsASolution, ASumThatNamesItsAddendTwiceIsSolved) {
  EXPECT_EQ(Solves("  rand bit [1:0] f, g;\n"
                   "  constraint c { f + (f & g) == 2; }\n",
                   "    if (f + (f & g) != 2) return 0;\n"),
            "4 4\n");
}

TEST(SolverFindsASolution, ASumOrDifferenceWithAStateVariableIsSolved) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  rand bit [3:0] c, d, e, z;\n"
                       "  int k = 9;\n"
                       "  constraint r { k + c == 12; k - d == 4;\n"
                       "    z + e == 11; }\n"
                       "endclass\n"
                       "module t;\n"
                       "  int n, held = 0;\n"
                       "  initial begin\n"
                       "    static C o = new;\n"
                       "    o.z = 6;\n"
                       "    o.z.rand_mode(0);\n"
                       "    for (n = 0; n < 16; n++)\n"
                       "      if (o.randomize() && o.c == 3 && o.d == 5 &&\n"
                       "          o.z == 6 && o.e == 5) held++;\n"
                       "    $display(\"%0d\", held);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "16\n");
}

}  // namespace
