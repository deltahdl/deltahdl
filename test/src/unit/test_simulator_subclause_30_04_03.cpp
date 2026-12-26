#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(SpecifyPathSim, EdgeSensitivePathSimulates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t(input clk, output q);\n"
      "  logic [7:0] x;\n"
      "  specify\n"
      "    (posedge clk => q) = 5;\n"
      "  endspecify\n"
      "  initial x = 8'd33;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 33u);
}

std::string EdgePathDesign(const std::string& clk_decl, const std::string& body,
                           const std::string& paths, const std::string& clk0,
                           const std::string& stimulus) {
  return "module mygate(input " + clk_decl +
         "clk, input d, output y);\n"
         "  assign y = " +
         body +
         ";\n"
         "  specify\n" +
         paths +
         "  endspecify\n"
         "endmodule\n"
         "module top;\n"
         "  logic " +
         clk_decl +
         "clk;\n"
         "  logic d;\n"
         "  wire ty;\n"
         "  mygate u(.clk(clk), .d(d), .y(ty));\n"
         "  always @(ty) if ($time >= 8) $display(\"t=%0t y=%b\", $time, ty);\n"
         "  initial begin\n"
         "    clk = " +
         clk0 + "; d = 1;\n" + stimulus +
         "  end\n"
         "endmodule\n";
}

TEST(EdgeSensitivePathRun, EachEdgeTakesItsOwnPath) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(EdgePathDesign("", "clk & d",
                                "    (posedge clk => (y : d)) = (3, 5);\n"
                                "    (negedge clk => (y : d)) = (1, 2);\n",
                                "0",
                                "    #10 clk = 1;\n"
                                "    #10 clk = 0;\n"),
                 f),
      "t=13 y=1\nt=22 y=0\n");
}

TEST(EdgeSensitivePathRun, InvertingLogicTakesThePathOfTheEdgeThatOccurred) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(EdgePathDesign("", "~clk & d",
                                "    (negedge clk => (y -: d)) = (4, 6);\n"
                                "    (posedge clk => (y -: d)) = (1, 2);\n",
                                "1",
                                "    #10 clk = 0;\n"
                                "    #10 clk = 1;\n"),
                 f),
      "t=14 y=1\nt=22 y=0\n");
}

TEST(EdgeSensitivePathRun, VectorSourceEdgeIsDetectedOnItsLsb) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(EdgePathDesign("[1:0] ", "clk[0] & d",
                                "    (posedge clk => (y : d)) = (5, 5);\n"
                                "    (negedge clk => (y : d)) = (2, 2);\n",
                                "2'b00",
                                "    #10 clk = 2'b10;\n"
                                "    #10 clk = 2'b11;\n"
                                "    #10 clk = 2'b01;\n"
                                "    #10 clk = 2'b00;\n"),
                 f),
      "t=25 y=1\nt=42 y=0\n");
}

TEST(EdgeSensitivePathRun, SelectSourceEdgeIsDetectedOnTheSelectedBit) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(EdgePathDesign("[1:0] ", "clk[1] & d",
                                "    (posedge clk[1] => (y : d)) = (5, 5);\n"
                                "    (negedge clk[1] => (y : d)) = (2, 2);\n",
                                "2'b00",
                                "    #10 clk = 2'b10;\n"
                                "    #10 clk = 2'b11;\n"
                                "    #10 clk = 2'b01;\n"
                                "    #10 clk = 2'b00;\n"),
                 f),
      "t=15 y=1\nt=32 y=0\n");
}

TEST(EdgeSensitivePathRun, ConditionalEdgePathsBesideAnOtherEdgePath) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module mygate(input clk, input data, input reset, input cntrl,\n"
          "              output q);\n"
          "  assign q = clk & data;\n"
          "  specify\n"
          "    if (reset) (posedge clk => (q : data)) = (15, 8);\n"
          "    if (!reset && cntrl) (posedge clk => (q : data)) = (6, 2);\n"
          "    (negedge clk => (q : data)) = (8, 2);\n"
          "  endspecify\n"
          "endmodule\n"
          "module top;\n"
          "  logic clk, data, reset, cntrl;\n"
          "  wire tq;\n"
          "  mygate u(.clk(clk), .data(data), .reset(reset), .cntrl(cntrl),\n"
          "           .q(tq));\n"
          "  always @(tq) if ($time >= 8) $display(\"t=%0t q=%b\", $time, "
          "tq);\n"
          "  initial begin\n"
          "    clk = 0; data = 1; reset = 1; cntrl = 0;\n"
          "    #10 clk = 1;\n"
          "    #20 begin clk = 0; reset = 0; cntrl = 1; end\n"
          "    #10 clk = 1;\n"
          "    #10 clk = 0;\n"
          "  end\n"
          "endmodule\n",
          f),
      "t=25 q=1\nt=32 q=0\nt=46 q=1\nt=52 q=0\n");
}

std::string BothEdgesRun(const std::string& path) {
  SimFixture f;
  return RunCapture(EdgePathDesign("", "clk & d", path, "0",
                                   "    #10 clk = 1;\n"
                                   "    #10 clk = 0;\n"),
                    f);
}

TEST(EdgeSensitivePathRun, PathWithNoEdgeIdentifierIsActiveOnBothEdges) {
  EXPECT_EQ(BothEdgesRun("    (clk => (y : d)) = (3, 5);\n"),
            "t=13 y=1\nt=25 y=0\n");
}

TEST(EdgeSensitivePathRun, EdgeKeywordPathIsActiveOnBothEdges) {
  EXPECT_EQ(BothEdgesRun("    (edge clk => (y : d)) = (3, 5);\n"),
            "t=13 y=1\nt=25 y=0\n");
}

std::string DataPathRun(const std::string& source, const std::string& dest) {
  return BothEdgesRun("    (posedge clk " + source + "=> (" + dest +
                      ")) = (3, 5);\n"
                      "    (negedge clk " +
                      source + "=> (" + dest + ")) = (4, 6);\n");
}

TEST(EdgeSensitivePathRun, PositiveDestinationPolarityLeavesTimingUnchanged) {
  EXPECT_EQ(DataPathRun("", "y +: d"), "t=13 y=1\nt=26 y=0\n");
}

TEST(EdgeSensitivePathRun, NegativeDestinationPolarityLeavesTimingUnchanged) {
  EXPECT_EQ(DataPathRun("", "y -: d"), "t=13 y=1\nt=26 y=0\n");
}

TEST(EdgeSensitivePathRun, NoDestinationPolarityLeavesTimingUnchanged) {
  EXPECT_EQ(DataPathRun("", "y : d"), "t=13 y=1\nt=26 y=0\n");
}

TEST(EdgeSensitivePathRun, NegativeSourcePolarityLeavesTimingUnchanged) {
  EXPECT_EQ(DataPathRun("- ", "y : d"), "t=13 y=1\nt=26 y=0\n");
}

TEST(EdgeSensitivePathRun, ConstantDataSourceLeavesTimingUnchanged) {
  EXPECT_EQ(DataPathRun("", "y : 1'b0"), "t=13 y=1\nt=26 y=0\n");
}

TEST(EdgeSensitivePathRun, DataSourceExpressionTheLogicIgnoresLeavesTiming) {
  EXPECT_EQ(DataPathRun("", "y -: ~clk | d"), "t=13 y=1\nt=26 y=0\n");
}

std::string PartSelectSourceRun(const std::string& range,
                                const std::string& body,
                                const std::string& select) {
  SimFixture f;
  return RunCapture(EdgePathDesign(range, body,
                                   "    (posedge clk" + select +
                                       " => (y : d)) = (5, 5);\n"
                                       "    (negedge clk" +
                                       select + " => (y : d)) = (2, 2);\n",
                                   "4'b0000",
                                   "    #10 clk = 4'b0010;\n"
                                   "    #10 clk = 4'b0110;\n"
                                   "    #10 clk = 4'b0100;\n"
                                   "    #10 clk = 4'b0000;\n"),
                    f);
}

TEST(EdgeSensitivePathRun, PartSelectSourceEdgeIsDetectedOnItsLsb) {
  EXPECT_EQ(PartSelectSourceRun("[3:0] ", "clk[1] & d", "[2:1]"),
            "t=15 y=1\nt=32 y=0\n");
}

TEST(EdgeSensitivePathRun, AscendingPartSelectSourceEdgeIsOnItsRightmostBit) {
  EXPECT_EQ(PartSelectSourceRun("[0:3] ", "clk[2] & d", "[1:2]"),
            "t=15 y=1\nt=32 y=0\n");
}

TEST(EdgeSensitivePathRun, ASelectOutsideItsVectorHasNoEdge) {
  SimFixture f;
  EXPECT_EQ(RunCapture(EdgePathDesign("[1:0] ", "clk[0] & d",
                                      "    (posedge clk[5] => (y : d)) = 5;\n",
                                      "2'b00", "    #10 clk = 2'b11;\n"),
                       f),
            "t=10 y=1\n");
}

TEST(EdgeSensitivePathRun, AWholeVectorKeepsItsLsbEdgeBesideASelectOfIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module mygate(input [1:0] clk, input d,\n"
                       "              output y, output z);\n"
                       "  assign y = clk[0] & d;\n"
                       "  assign z = clk[1] & d;\n"
                       "  specify\n"
                       "    (posedge clk => (y : d)) = 5;\n"
                       "    (posedge clk[1] => (z : d)) = 3;\n"
                       "  endspecify\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic [1:0] clk;\n"
                       "  logic d;\n"
                       "  wire ty, tz;\n"
                       "  mygate u(.clk(clk), .d(d), .y(ty), .z(tz));\n"
                       "  always @(ty) if ($time >= 8)\n"
                       "    $display(\"t=%0t y=%b\", $time, ty);\n"
                       "  always @(tz) if ($time >= 8)\n"
                       "    $display(\"t=%0t z=%b\", $time, tz);\n"
                       "  initial begin\n"
                       "    clk = 2'b00; d = 1;\n"
                       "    #10 clk = 2'b01;\n"
                       "    #10 clk = 2'b11;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t=15 y=1\nt=23 z=1\n");
}

TEST(EdgeSensitivePathRun, EdgePathsToTwoBitsDelayEachBitOnItsOwn) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module ff(input clk, input [1:0] d, output reg [1:0] q);\n"
                 "  always @(posedge clk) q = d;\n"
                 "  specify\n"
                 "    (posedge clk => (q[0] : d)) = 2;\n"
                 "    (posedge clk => (q[1] : d)) = 7;\n"
                 "  endspecify\n"
                 "endmodule\n"
                 "module top;\n"
                 "  logic clk;\n"
                 "  logic [1:0] d;\n"
                 "  wire [1:0] y;\n"
                 "  ff u(.clk(clk), .d(d), .q(y));\n"
                 "  always @(y) if ($time > 0)\n"
                 "    $display(\"t=%0t y=%b\", $time, y);\n"
                 "  initial begin\n"
                 "    clk = 0; d = 0;\n"
                 "    #5 clk = 1;\n"
                 "    #5 clk = 0; d = 3;\n"
                 "    #10 clk = 1;\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "t=7 y=x0\nt=12 y=00\nt=22 y=01\nt=27 y=11\n");
}

TEST(EdgeSensitivePathRun, AnEdgeOfAnElementIsDetectedOnItsLsb) {
  const std::string kRisesWithItsOwnLsb = "t=25 y=1\nt=42 y=0\n";
  EXPECT_EQ(PartSelectSourceRun("[1:0][1:0] ", "clk[1][0] & d", "[1]"),
            kRisesWithItsOwnLsb);
  EXPECT_EQ(PartSelectSourceRun("[0:1][1:0] ", "clk[0][0] & d", "[0]"),
            kRisesWithItsOwnLsb);
  EXPECT_EQ(PartSelectSourceRun("[2:0][1:0] ", "clk[1][0] & d", "[2:1]"),
            kRisesWithItsOwnLsb);
}

}  // namespace
