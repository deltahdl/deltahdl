#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "simulator/switch_network.h"

using namespace delta;

namespace {

TEST(BidirectionalSwitchNetwork, ConductsAlwaysForTranAndRtranIgnoringControl) {
  EXPECT_TRUE(BidirSwitchConducts(BidirSwitchKind::kTran, {0, 0}));
  EXPECT_TRUE(BidirSwitchConducts(BidirSwitchKind::kTran, {1, 0}));
  EXPECT_TRUE(BidirSwitchConducts(BidirSwitchKind::kTran, {0, 1}));
  EXPECT_TRUE(BidirSwitchConducts(BidirSwitchKind::kTran, {1, 1}));
  EXPECT_TRUE(BidirSwitchConducts(BidirSwitchKind::kRtran, {0, 1}));
  EXPECT_TRUE(BidirSwitchConducts(BidirSwitchKind::kRtran, {1, 1}));
}

TEST(BidirectionalSwitchNetwork,
     ControlIsUnknownDistinguishesIfVariantsFromTran) {
  EXPECT_FALSE(BidirSwitchControlIsUnknown(BidirSwitchKind::kTran, {0, 1}));
  EXPECT_FALSE(BidirSwitchControlIsUnknown(BidirSwitchKind::kRtran, {1, 1}));
  EXPECT_FALSE(BidirSwitchControlIsUnknown(BidirSwitchKind::kTranif1, {0, 0}));
  EXPECT_FALSE(BidirSwitchControlIsUnknown(BidirSwitchKind::kTranif1, {1, 0}));
  EXPECT_TRUE(BidirSwitchControlIsUnknown(BidirSwitchKind::kTranif1, {0, 1}));
  EXPECT_TRUE(BidirSwitchControlIsUnknown(BidirSwitchKind::kTranif1, {1, 1}));
  EXPECT_TRUE(BidirSwitchControlIsUnknown(BidirSwitchKind::kTranif0, {0, 1}));
  EXPECT_TRUE(BidirSwitchControlIsUnknown(BidirSwitchKind::kRtranif1, {1, 1}));
}

std::string RunSwitch(const std::string& net_decl, const std::string& kind,
                      const std::string& control) {
  SimFixture f;
  return RunCapture("module top;\n" + net_decl + "  logic c = 1'b" + control +
                        ";\n"
                        "  assign a = 1'b1;\n"
                        "  " +
                        kind +
                        " t (a, b, c);\n"
                        "  initial #1 $display(\"a=%b b=%b\", a, b);\n"
                        "endmodule\n",
                    f);
}

TEST(BidirectionalSwitchNetwork, BuiltinNetSwitchWithUnknownControlGivesX) {
  for (const char* kind : {"tranif1", "tranif0", "rtranif1", "rtranif0"}) {
    for (const char* control : {"x", "z"}) {
      EXPECT_EQ(RunSwitch("  wire a, b;\n", kind, control), "a=1 b=x\n")
          << kind << " " << control;
    }
  }
}

constexpr const char* kOredNets =
    "  function automatic logic ored(input logic d[]);\n"
    "    ored = 1'b0;\n"
    "    foreach (d[i]) ored |= d[i];\n"
    "  endfunction\n"
    "  nettype logic ored_t with ored;\n"
    "  ored_t a, b;\n"
    "  assign b = 1'b0;\n";

TEST(BidirectionalSwitchNetwork, UserDefinedNetSwitchWithUnknownControlIsOff) {
  for (const char* kind : {"tranif1", "tranif0"}) {
    for (const char* control : {"x", "z"}) {
      EXPECT_EQ(RunSwitch(kOredNets, kind, control), "a=1 b=0\n")
          << kind << " " << control;
    }
  }
}

TEST(BidirectionalSwitchNetwork, UserDefinedNetSwitchWithKnownControlConducts) {
  EXPECT_EQ(RunSwitch(kOredNets, "tranif1", "1"), "a=1 b=1\n");
  EXPECT_EQ(RunSwitch(kOredNets, "tranif0", "0"), "a=1 b=1\n");
  EXPECT_EQ(RunSwitch(kOredNets, "tranif1", "0"), "a=1 b=0\n");
  EXPECT_EQ(RunSwitch(kOredNets, "tranif0", "1"), "a=1 b=0\n");
}

TEST(BidirectionalSwitchNetwork,
     BuiltinNetSwitchWithUnknownControlKeepsALevelBothSidesShare) {
  for (const char* kind : {"tranif1", "tranif0", "rtranif1", "rtranif0"}) {
    for (const char* control : {"x", "z"}) {
      EXPECT_EQ(RunSwitch("  wire a, b;\n  assign b = 1'b1;\n", kind, control),
                "a=1 b=1\n")
          << kind << " " << control;
    }
  }
}

struct EnabledSwitch {
  const char* kind;
  const char* off;
  const char* on;
};

std::string ChainThroughASwitchShown(const EnabledSwitch& sw) {
  SimFixture f;
  return RunCapture(
      "module top;\n"
      "  wire a, b, c;\n"
      "  logic g = 1'b" +
          std::string(sw.off) +
          ";\n"
          "  assign a = 1'b1;\n"
          "  tran t1 (a, b);\n"
          "  " +
          sw.kind +
          " t2 (b, c, g);\n"
          "  initial begin\n"
          "    #1 $display(\"b=%b c=%b\", b, c);\n"
          "    g = 1'b" +
          sw.on +
          ";\n"
          "    #1 $display(\"b=%b c=%b\", b, c);\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(BidirectionalSwitchNetwork, ASignalCrossesAChainUpToAnOffSwitch) {
  const EnabledSwitch kSwitches[] = {{"tranif1", "0", "1"},
                                     {"tranif0", "1", "0"},
                                     {"rtranif1", "0", "1"},
                                     {"rtranif0", "1", "0"}};
  for (const EnabledSwitch& sw : kSwitches) {
    EXPECT_EQ(ChainThroughASwitchShown(sw), "b=1 c=z\nb=1 c=1\n") << sw.kind;
  }
}

}  // namespace
