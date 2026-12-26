#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct ConnectionCase {
  std::string ports;
  std::string body;
  std::string path;
  std::string top_decl;
  std::string connect;
  std::string stimulus;
};

std::string ConnectionRun(const ConnectionCase& c) {
  SimFixture f;
  return RunCapture("module leaf" + c.ports + ";\n  " + c.body +
                        "\n  specify\n    " + c.path +
                        "\n  endspecify\nendmodule\n"
                        "module top;\n  " +
                        c.top_decl + "\n  leaf u(" + c.connect +
                        ");\n"
                        "  always @(y) if ($time >= 10)\n"
                        "    $display(\"t=%0t y=%b\", $time, y);\n"
                        "  initial begin\n    " +
                        c.stimulus + "\n  end\nendmodule\n",
                    f);
}

TEST(FullAndParallelConnectionRun, FullPathDelaysAnotherBitPosition) {
  EXPECT_EQ(ConnectionRun({"(input [1:0] a, output [1:0] y)",
                           "assign y = {a[0], 1'b0};", "(a *> y) = 7;",
                           "logic [1:0] a; wire [1:0] y;", ".a(a), .y(y)",
                           "a = 0; #20 a = 2'b01;"}),
            "t=27 y=10\n");
}

TEST(FullAndParallelConnectionRun, FullPathDelaysAScalarFromAnyVectorBit) {
  EXPECT_EQ(
      ConnectionRun({"(input [3:0] a, output y)", "assign y = |a;",
                     "(a *> y) = 6;", "logic [3:0] a; wire y;", ".a(a), .y(y)",
                     "a = 0; #20 a = 4'b0100; #20 a = 0;"}),
      "t=26 y=1\nt=46 y=0\n");
}

TEST(FullAndParallelConnectionRun, FullPathDelaysEveryBitFromAScalar) {
  EXPECT_EQ(ConnectionRun({"(input s, output [3:0] y)", "assign y = {4{s}};",
                           "(s *> y) = 5;", "logic s; wire [3:0] y;",
                           ".s(s), .y(y)", "s = 0; #20 s = 1;"}),
            "t=25 y=1111\n");
}

TEST(FullAndParallelConnectionRun, FullPathBetweenVectorsOfDifferentWidths) {
  EXPECT_EQ(ConnectionRun({"(input [3:0] a, output [1:0] y)",
                           "assign y = {a[0], a[3]};", "(a *> y) = 4;",
                           "logic [3:0] a; wire [1:0] y;", ".a(a), .y(y)",
                           "a = 0; #20 a = 4'b1001;"}),
            "t=24 y=11\n");
}

TEST(FullAndParallelConnectionRun, ParallelPathDelaysEachBitOnItsOwn) {
  EXPECT_EQ(ConnectionRun({"(input [3:0] a, output [3:0] y)", "assign y = a;",
                           "(a => y) = (3, 4);", "logic [3:0] a; wire [3:0] y;",
                           ".a(a), .y(y)",
                           "a = 0; #20 a = 4'b0101; #20 a = 4'b1010;"}),
            "t=23 y=0101\nt=43 y=1111\nt=44 y=1010\n");
}

TEST(FullAndParallelConnectionRun, ParallelPathLeavesOtherBitsUnchanged) {
  EXPECT_EQ(ConnectionRun({"(input [3:0] a, output [3:0] y)", "assign y = a;",
                           "(a => y) = 5;", "logic [3:0] a; wire [3:0] y;",
                           ".a(a), .y(y)",
                           "a = 4'b1100; #20 a = 4'b1101; #20 a = 4'b1100;"}),
            "t=25 y=1101\nt=45 y=1100\n");
}

TEST(FullAndParallelConnectionRun, MultiplexerExampleTakesEachPathsDelay) {
  EXPECT_EQ(
      ConnectionRun({"(input [7:0] in1, in2, input s, output [7:0] q)",
                     "assign q = s ? in2 : in1;",
                     "(in1 => q) = (3, 4);\n    (in2 => q) = (2, 3);\n"
                     "    (s *> q) = 1;",
                     "logic [7:0] in1, in2; logic s; wire [7:0] y;",
                     ".in1(in1), .in2(in2), .s(s), .q(y)",
                     "in1 = 0; in2 = 8'hff; s = 0;\n    #20 in1 = 8'h01;\n"
                     "    #20 s = 1;\n    #20 in2 = 8'h00;"}),
      "t=23 y=00000001\nt=41 y=11111111\nt=63 y=00000000\n");
}

TEST(FullAndParallelConnectionRun, ParallelPathFallOfOneBitTakesFall) {
  EXPECT_EQ(ConnectionRun({"(input [3:0] a, output [3:0] y)", "assign y = a;",
                           "(a => y) = (3, 4);", "logic [3:0] a; wire [3:0] y;",
                           ".a(a), .y(y)", "a = 4'b1111; #20 a = 4'b1110;"}),
            "t=24 y=1110\n");
}

TEST(FullAndParallelConnectionRun, FullPathDelaysEachBitOnItsOwn) {
  EXPECT_EQ(ConnectionRun({"(input [1:0] a, output [1:0] y)",
                           "assign y = {a[0], ~a[0]};", "(a *> y) = (3, 4);",
                           "logic [1:0] a; wire [1:0] y;", ".a(a), .y(y)",
                           "a = 0; #20 a = 2'b01;"}),
            "t=23 y=11\nt=24 y=10\n");
}

constexpr const char* kTwoVectors = "logic [1:0] a, b; wire [1:0] y;";
constexpr const char* kTwoVectorPorts = ".a(a), .b(b), .y(y)";
constexpr const char* kOpensOneBitOfEach =
    "a = 2'b01; b = 2'b10; #20 a = 2'b11; b = 2'b11;";

TEST(FullAndParallelConnectionRun, EachBitIsTimedFromTheSourceBitItIsJoinedTo) {
  const std::string kPaths = "(a => y) = 7;\n    (b => y) = 3;";
  for (const char* const kPorts :
       {"(input [1:0] a, b, output [1:0] y)",
        "(input [2:1] a, input [0:1] b, output [5:4] y)",
        "(input [2:1] a, input [0:1] b, output [4:5] y)"}) {
    EXPECT_EQ(ConnectionRun({kPorts, "assign y = a & b;", kPaths, kTwoVectors,
                             kTwoVectorPorts, kOpensOneBitOfEach}),
              "t=23 y=01\nt=27 y=11\n")
        << kPorts;
  }
}

TEST(FullAndParallelConnectionRun, SelectsAreJoinedByTheirPlaceInTheSelect) {
  EXPECT_EQ(ConnectionRun(
                {"(input [3:0] a, input [1:0] b, output [3:0] y)",
                 "assign y = {a[3:2] & b, 2'b0};",
                 "(a[3:2] => y[3:2]) = 7;\n    (b[1:0] => y[3:2]) = 3;",
                 "logic [3:0] a; logic [1:0] b; wire [3:0] y;", kTwoVectorPorts,
                 "a = 4'b0100; b = 2'b10; #20 a = 4'b1100; b = 2'b11;"}),
            "t=23 y=0100\nt=27 y=1100\n");
}

TEST(FullAndParallelConnectionRun, APathToOneBitDelaysThatBitAlone) {
  for (const std::string kJoin : {" => ", " *> "}) {
    EXPECT_EQ(ConnectionRun({"(input [1:0] a, output [1:0] y)", "assign y = a;",
                             "(a[0]" + kJoin + "y[0]) = 2;\n    (a[1]" + kJoin +
                                 "y[1]) = 7;",
                             "logic [1:0] a; wire [1:0] y;", ".a(a), .y(y)",
                             "a = 0; #20 a = 3; #20 a = 1; #20 a = 2;"}),
              "t=22 y=01\nt=27 y=11\nt=47 y=01\nt=62 y=00\nt=67 y=10\n");
  }
}

TEST(FullAndParallelConnectionRun, ABitNoPathEndsAtMovesAtOnce) {
  EXPECT_EQ(
      ConnectionRun({"(input [1:0] a, output [1:0] y)", "assign y = a;",
                     "(a[1] => y[1]) = 7;", "logic [1:0] a; wire [1:0] y;",
                     ".a(a), .y(y)", "a = 0; #20 a = 3; #20 a = 0;"}),
      "t=20 y=01\nt=27 y=11\nt=40 y=10\nt=47 y=00\n");
}

TEST(FullAndParallelConnectionRun, ABitMovedByAnotherSourceBitIsTimedFromIt) {
  EXPECT_EQ(ConnectionRun({"(input [1:0] a, output [1:0] y)",
                           "assign y = a + 1;", "(a => y) = 7;",
                           "logic [1:0] a; wire [1:0] y;", ".a(a), .y(y)",
                           "a = 0; #20 a = 1; #20 a = 3; #20 a = 2;"}),
            "t=27 y=10\nt=47 y=00\nt=67 y=11\n");
}

TEST(FullAndParallelConnectionRun, ABitLeavingZTakesItsOwnDelay) {
  EXPECT_EQ(ConnectionRun({"(input [1:0] a, input e, output [1:0] y)",
                           "assign y = e ? a : 2'bz;",
                           "(a => y) = 9;\n    (e *> y) = (1, 2, 3, 4, 5, 6);",
                           "logic [1:0] a; logic e; wire [1:0] y;",
                           ".a(a), .e(e), .y(y)",
                           "a = 2'b01; e = 1; #20 e = 0; #20 e = 1;"}),
            "t=23 y=z1\nt=25 y=zz\nt=44 y=z1\nt=46 y=01\n");
}

TEST(FullAndParallelConnectionRun, BitsPastTheFirstWordAreTimedAlike) {
  EXPECT_EQ(
      ConnectionRun({"(input [69:0] a, output [69:0] y)", "assign y = a;",
                     "(a => y) = (3, 4);",
                     "logic [69:0] a; wire [69:0] v;\n"
                     "  wire [1:0] y = {v[69], v[0]};",
                     ".a(a), .y(v)", "a = 1; #20 a = 70'h200000000000000000;"}),
      "t=23 y=11\nt=24 y=10\n");
}

TEST(FullAndParallelConnectionRun, EachBitIsTimedWhateverTheOutputIsJoinedTo) {
  struct Joined {
    const char* decl;
    const char* connection;
    const char* waves;
  };
  const std::string kLeaf = "(input [1:0] a, output [1:0] y)";
  for (const Joined& joined : std::vector<Joined>{
           {.decl = "wire [3:0] y;",
            .connection = "y",
            .waves = "t=23 y=0011\nt=24 y=0010\n"},
           {.decl = "wire [3:0] y; assign y[0] = 0; assign y[3] = 0;",
            .connection = "y[2:1]",
            .waves = "t=23 y=0110\nt=24 y=0100\n"},
           {.decl = "logic [3:0] y; assign y[0] = 0; assign y[3] = 0;",
            .connection = "y[2:1]",
            .waves = "t=23 y=0110\nt=24 y=0100\n"},
           {.decl = "wire p, q; wire [1:0] y = {p, q};",
            .connection = "{p, q}",
            .waves = "t=23 y=11\nt=24 y=10\n"}}) {
    EXPECT_EQ(
        ConnectionRun({kLeaf, "assign y = a;", "(a => y) = (3, 4);",
                       std::string("logic [1:0] a; ") + joined.decl,
                       std::string(".a(a), .y(") + joined.connection + ")",
                       "a = 1; #20 a = 2;"}),
        joined.waves)
        << joined.decl;
  }
}

TEST(FullAndParallelConnectionRun, SignBitsFollowTheHighestBitOfTheOutput) {
  EXPECT_EQ(
      ConnectionRun({"(input [1:0] a, output signed [1:0] y)", "assign y = a;",
                     "(a => y) = (3, 4);", "logic [1:0] a; wire [3:0] y;",
                     ".a(a), .y(y)", "a = 1; #20 a = 2;"}),
      "t=23 y=1111\nt=24 y=1110\n");
}

std::string TopRun(const std::string& ports, const std::string& body,
                   const std::string& stimulus) {
  SimFixture f;
  return RunCapture("module top" + ports +
                        ";\n  reg [1:0] r;\n  assign a = r;\n  " + body +
                        "\n  always @(y) if ($time >= 10)\n"
                        "    $display(\"t=%0t y=%b\", $time, y);\n"
                        "  initial begin " +
                        stimulus + " end\nendmodule\n",
                    f);
}

TEST(FullAndParallelConnectionRun, APartAssignedInsideTheModuleIsTimedByBit) {
  EXPECT_EQ(TopRun("(inout wire [1:0] a, output logic [3:0] y)",
                   "assign y[3:2] = a; assign y[1:0] = 0;\n"
                   "  specify (a => y[3:2]) = (3, 4); endspecify",
                   "r = 1; #20 r = 2;"),
            "t=23 y=1100\nt=24 y=1000\n");
}

TEST(FullAndParallelConnectionRun, AnOutputAssignedWholeInsideIsTimedByBit) {
  for (const std::string kKind : {"logic", "wire"}) {
    for (const std::string kValue : {"{a[0], ~a[0]}", "a[0] ? 1.6 : 1.4"}) {
      EXPECT_EQ(TopRun("(inout wire [1:0] a, output " + kKind + " [1:0] y)",
                       "assign y = " + kValue +
                           ";\n  specify (a *> y) = (3, 4); endspecify",
                       "r = 0; #20 r = 1;"),
                "t=23 y=11\nt=24 y=10\n")
          << kKind << " " << kValue;
    }
  }
}

TEST(FullAndParallelConnectionRun, ABitFeedsAnotherWhileAThirdIsStillPending) {
  EXPECT_EQ(
      TopRun("(inout wire [1:0] a, output wire [2:0] y)",
             "assign y = {a[0], y[0] & a[1], a[0]};\n"
             "  specify (a[0] => y[0]) = 2; (a[0] => y[2]) = 20; endspecify",
             "r = 2; #50 r = 3;"),
      "t=20 y=000\nt=52 y=011\nt=70 y=111\n");
}

std::string ElementRun(const std::string& port, const std::string& body,
                       const std::string& paths, const std::string& joined) {
  SimFixture f;
  return RunCapture("module leaf(input a, output " + port + ");\n  " + body +
                        "\n  specify\n    " + paths +
                        "\n  endspecify\nendmodule\n"
                        "module top;\n"
                        "  logic a;\n  " +
                        joined +
                        "\n  leaf u(.a(a), .y(v));\n"
                        "  logic [3:0] was;\n"
                        "  initial begin a = 0; #20 a = 1; #20 a = 0; end\n"
                        "  initial repeat (50) begin\n"
                        "    #1 if ($time > 10 && was !== {v[1], v[0]})\n"
                        "      $display(\"%0t %b\", $time, {v[1], v[0]});\n"
                        "    was = {v[1], v[0]};\n"
                        "  end\n"
                        "endmodule\n",
                    f);
}

TEST(FullAndParallelConnectionRun, ElementsOfAnArrayOutputAreTimedApart) {
  const std::string kBody = "assign y[0] = a; assign y[1] = ~a;";
  for (const std::string kKind : {"logic", "wire"}) {
    EXPECT_EQ(ElementRun(kKind + " y [1:0]", kBody, "(a *> y) = (3, 7);",
                         kKind + " v [1:0];"),
              "23 11\n27 01\n43 11\n47 10\n")
        << kKind;
    EXPECT_EQ(
        ElementRun(kKind + " y [1:0]", kBody,
                   "(a => y[0]) = 3; (a => y[1]) = 7;", kKind + " v [1:0];"),
        "23 11\n27 01\n43 00\n47 10\n")
        << kKind;
  }
}

TEST(FullAndParallelConnectionRun, ElementsOfAnAscendingArrayAreTimedApart) {
  EXPECT_EQ(ElementRun("logic y [4:5]", "assign y[5] = a; assign y[4] = ~a;",
                       "(a => y[5]) = 3; (a => y[4]) = 7;", "logic v [1:0];"),
            "23 11\n27 01\n43 00\n47 10\n");
}

TEST(FullAndParallelConnectionRun, BitsOfAnArraysElementsAreTimedApart) {
  EXPECT_EQ(ElementRun("logic [1:0] y [1:0]",
                       "assign y[0] = {a, ~a}; assign y[1] = {2{a}};",
                       "(a *> y[0]) = (3, 7); (a *> y[1]) = 5;",
                       "logic [1:0] v [1:0];"),
            "23 0011\n25 1111\n27 1110\n43 1111\n45 0011\n47 0001\n");
}

TEST(FullAndParallelConnectionRun, APathToAnElementOfAPackedArrayDelaysItAll) {
  EXPECT_EQ(ElementRun("[1:0][1:0] y", "assign y = {4{a}};",
                       "(a *> y[1]) = (3, 7);", "wire [1:0][1:0] v;"),
            "20 0011\n23 1111\n40 1100\n47 0000\n");
}

TEST(FullAndParallelConnectionRun, ARealOutputMovesWholeAfterItsDelay) {
  EXPECT_EQ(ConnectionRun({"(input a, output real y)",
                           "assign y = a ? 1.5 : 0.25;", "(a *> y) = 3;",
                           "logic a; real v; wire [2:0] y = $rtoi(v * 4);",
                           ".a(a), .y(v)", "a = 0; #20 a = 1; #20 a = 0;"}),
            "t=23 y=110\nt=43 y=001\n");
}

TEST(FullAndParallelConnectionRun, AnArrayAssignedAPatternMovesAfterItsDelay) {
  EXPECT_EQ(ElementRun("logic y [1:0]", "assign y = '{a, 1'b1};",
                       "(a *> y) = 3;", "logic v [1:0];"),
            "23 11\n43 01\n");
}

TEST(FullAndParallelConnectionRun, APathFromAnElementIsTimedFromAnyBitOfIt) {
  EXPECT_EQ(
      ConnectionRun(
          {"(input [1:0][1:0] a, input b, output y)", "assign y = ^a ^ b;",
           "(a[1] *> y) = 7;\n    (a[0] *> y) = 5;\n    (b => y) = 2;",
           "logic [3:0] a; logic b; wire y;", kTwoVectorPorts,
           "a = 0; b = 0; #20 a = 4'b1000; #20 a = 4'b1010;\n"
           "    #20 a = 4'b0010; #20 b = 1;"}),
      "t=27 y=1\nt=45 y=0\nt=67 y=1\nt=82 y=0\n");
}

TEST(FullAndParallelConnectionRun, ElementsAreJoinedBitToBit) {
  EXPECT_EQ(ConnectionRun({"(input [1:0][1:0] a, output [1:0][1:0] y)",
                           "assign y = a;",
                           "(a[1] => y[0]) = 9;\n    (a[1] => y[1]) = (3, 7);",
                           "logic [3:0] a; wire [3:0] y;", ".a(a), .y(y)",
                           "a = 4'b0100; #20 a = 4'b1000;"}),
            "t=23 y=1100\nt=27 y=1000\n");
}

}  // namespace
