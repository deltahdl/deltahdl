#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kSingleBit =
    "a resistive bidirectional pass switch terminal connects to a single bit";

struct ResistiveSwitch {
  const char* open;
  const char* close;
};

constexpr ResistiveSwitch kResistiveSwitches[] = {
    {"rtran r(", ");"}, {"rtranif0 r(", ", en);"}, {"rtranif1 r(", ", en);"}};

std::string SwitchInBlock(const std::string& module_decls,
                          const std::string& block_decls,
                          const std::string& inst) {
  return "module m;\n  " + module_decls + "\n  if (1) begin : g\n    " +
         block_decls + "\n    " + inst + "\n  end\nendmodule\n";
}

::testing::AssertionResult AcceptedSwitch(const std::string& src) {
  ElabFixture f;
  ElaborateSrc(src, f);
  if (!f.has_errors) return ::testing::AssertionSuccess();
  return ::testing::AssertionFailure() << "an error was reported for:\n" << src;
}

::testing::AssertionResult ReportedSwitch(const std::string& src,
                                          const char* message, uint32_t line) {
  ElabFixture f;
  ElaborateSrc(src, f);
  return ReportedError(f.diag.Diagnostics(), message, line, "28.8");
}

TEST(BidirectionalSwitchTerminals, AGenerateBlocksOwnNetIsJudged) {
  const std::string kNets = "wire a, b; wire [3:0] v;";
  for (const auto& [kOpen, kClose] : kResistiveSwitches) {
    for (const char* bit : {"a, b", "v[2], b", "a, v[0]"}) {
      EXPECT_TRUE(AcceptedSwitch(
          SwitchInBlock("wire en;", kNets, kOpen + std::string(bit) + kClose)))
          << kOpen << bit;
    }
    for (const char* wide : {"v, b", "a, v", "v[1:0], b", "a, v[1:0]"}) {
      EXPECT_TRUE(ReportedSwitch(
          SwitchInBlock("wire en;", kNets, kOpen + std::string(wide) + kClose),
          kSingleBit, 5))
          << kOpen << wide;
    }
  }
}

TEST(BidirectionalSwitchTerminals, AGenerateBlocksNetHidesTheModules) {
  EXPECT_TRUE(AcceptedSwitch(
      SwitchInBlock("wire b; wire [3:0] a;", "wire a;", "rtran r(a, b);")));
  EXPECT_TRUE(ReportedSwitch(
      SwitchInBlock("wire a, b;", "wire [3:0] a;", "rtran r(a, b);"),
      kSingleBit, 5));
  EXPECT_TRUE(
      ReportedSwitch(SwitchInBlock("wire a, b;", "logic a;", "rtran r(a, b);"),
                     kSingleBit, 5));
  EXPECT_TRUE(AcceptedSwitch(
      SwitchInBlock("wire b;", "logic a;", "rtran r(implied, b);")));
}

TEST(BidirectionalSwitchTerminals, ANetOfAnotherInstanceIsNotReported) {
  const std::string kOpen =
      "module sub;\n"
      "  wire w;\n"
      "  wire [3:0] v;\n"
      "endmodule\n"
      "module m;\n"
      "  wire a, en;\n"
      "  sub u();\n"
      "  ";
  for (const auto& [kSwitch, kClose] : kResistiveSwitches) {
    for (const char* terms : {"u.w, a", "a, u.w", "u.v[1], a"}) {
      EXPECT_TRUE(
          AcceptedSwitch(kOpen + kSwitch + terms + kClose + "\nendmodule\n"))
          << kSwitch << terms;
    }
    EXPECT_TRUE(ReportedSwitch(
        kOpen + kSwitch + "u.v[1:0], a" + kClose + "\nendmodule\n", kSingleBit,
        8))
        << kSwitch;
  }
}

TEST(BidirectionalSwitchTerminals, AWideMemberOfAStructNetIsReported) {
  EXPECT_TRUE(
      ReportedSwitch("module m;\n"
                     "  typedef struct packed { logic [1:0] f; } s_t;\n"
                     "  wire s_t s;\n"
                     "  wire b;\n"
                     "  rtran r(s.f, b);\n"
                     "endmodule\n",
                     kSingleBit, 5));
}

TEST(BidirectionalSwitchTerminals, OneBitOfANetOfTwoPackedDimensionsIsABit) {
  EXPECT_TRUE(
      AcceptedSwitch("module m;\n"
                     "  wire [3:0][1:0] v;\n"
                     "  wire b;\n"
                     "  rtran r(v[1][0], b);\n"
                     "endmodule\n"));
}

TEST(BidirectionalSwitchControlType, AGenerateBlocksRealControlIsReported) {
  EXPECT_TRUE(ReportedSwitch(
      SwitchInBlock("wire a, b;", "real c;", "tranif1 t(a, b, c);"),
      "control input of pass-enable switch cannot be of type 'real'", 5));
  EXPECT_TRUE(ReportedSwitch(
      SwitchInBlock("wire a, b, c;", "real c;", "tranif0 t(a, b, c);"),
      "control input of pass-enable switch cannot be of type 'real'", 5));
  EXPECT_TRUE(AcceptedSwitch(
      SwitchInBlock("wire a, b; real c;", "logic c;", "tranif1 t(a, b, c);")));
}

TEST(BidirectionalSwitchUdnt, ABuiltInNetOfAnotherInstanceJoinsABuiltIn) {
  EXPECT_TRUE(
      AcceptedSwitch("module sub;\n"
                     "  wire w;\n"
                     "endmodule\n"
                     "module m;\n"
                     "  wire a;\n"
                     "  sub u();\n"
                     "  tran t1(a, u.w);\n"
                     "  tran t2(u.w, a);\n"
                     "endmodule\n"));
}

TEST(BidirectionalSwitchTerminals, ASwitchOfAnotherTerminalCountConnectsNone) {
  ElabFixture f;
  auto* design = ElaborateSrcAllowingParseErrors(
      "module m;\n"
      "  wire [3:0] v;\n"
      "  wire b, en;\n"
      "  rtranif1 r1(v, b);\n"
      "  rtran r2(v, b, en);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  for (uint32_t line : {4U, 5U}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "incorrect number of terminals for gate instance",
                              line, "28.3"));
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "primitive output or inout terminal must be a "
                              "1-bit net or structural net expression (got "
                              "width 4)",
                              line, "4.9.6"));
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kSingleBit, line, "28.8"));
  }
  EXPECT_TRUE(design->top_modules[0]->bidir_switches.empty());
}

struct JudgedTerminal {
  const char* text;
  bool takes_one_bit;
};

::testing::AssertionResult JudgedAs(bool takes_one_bit, const std::string& src,
                                    uint32_t line) {
  return takes_one_bit ? AcceptedSwitch(src)
                       : ReportedSwitch(src, kSingleBit, line);
}

void ExpectTerminalsJudged(const std::string& before, const std::string& after,
                           const std::vector<JudgedTerminal>& terminals) {
  const auto kLine =
      static_cast<uint32_t>(std::ranges::count(before, '\n') + 1);
  for (const auto& [kOpen, kClose] : kResistiveSwitches) {
    for (const JudgedTerminal& terminal : terminals) {
      const std::string kText = terminal.text;
      for (const std::string& pair : {kText + ", b", "b, " + kText}) {
        std::string src = before;
        src.append(kOpen).append(pair).append(kClose).append("\n");
        src += after;
        EXPECT_TRUE(JudgedAs(terminal.takes_one_bit, src, kLine)) << src;
      }
    }
  }
}

TEST(BidirectionalSwitchTerminals, TheSelectsDecideHowManyBitsAreTaken) {
  ExpectTerminalsJudged(
      "module m;\n"
      "  typedef logic [1:0] pair_t;\n"
      "  typedef struct packed { logic f; } s_t;\n"
      "  wire [3:0][1:0] v;\n"
      "  wire c [2];\n"
      "  wire [1:0] e [2];\n"
      "  wire pair_t t;\n"
      "  wire pair_t [1:0] q;\n"
      "  typedef logic [1:0] row_t [2];\n"
      "  wire row_t z;\n"
      "  s_t s;\n"
      "  wire b, en;\n"
      "  ",
      "endmodule\n",
      {{"v[1][0]", true},
       {"v[1]", false},
       {"c[1]", true},
       {"c", false},
       {"e[1][0]", true},
       {"e[1]", false},
       {"t[0]", true},
       {"t", false},
       {"q[1][0]", true},
       {"q[1]", false},
       {"z[1][0]", true},
       {"z[1]", false},
       {"z", false},
       {"s.f", false}});
}

TEST(BidirectionalSwitchTerminals, APortIsJudgedByItsOwnBits) {
  ExpectTerminalsJudged(
      "module m(inout a, inout [1:0] v, inout [1:0][1:0] p,\n"
      "         output logic o);\n"
      "  wire b, en;\n"
      "  ",
      "endmodule\n",
      {{"a", true},
       {"v[0]", true},
       {"v", false},
       {"p[1][0]", true},
       {"p[1]", false},
       {"o", false}});
  ExpectTerminalsJudged(
      "typedef struct packed { logic [1:0] f; } s_t;\n"
      "module m(inout wire s_t s, inout wire a);\n"
      "  wire b, en;\n"
      "  ",
      "endmodule\n", {{"s.f", false}, {"a", true}});
  ExpectTerminalsJudged(
      "module m(a, v, p);\n"
      "  inout a;\n"
      "  inout [1:0] v;\n"
      "  inout [1:0][1:0] p;\n"
      "  wire b, en;\n"
      "  ",
      "endmodule\n",
      {{"a", true},
       {"v[0]", true},
       {"v", false},
       {"p[1][0]", true},
       {"p[1]", false}});
}

TEST(BidirectionalSwitchTerminals, ANetOfAnotherInstanceIsJudgedByItsBits) {
  ExpectTerminalsJudged(
      "module sub #(parameter int N = 1)(inout io, inout [1:0] vio);\n"
      "  typedef struct packed { logic [1:0] f; } s_t;\n"
      "  wire [N-1:0][1:0] p;\n"
      "  wire [N-1:0] v;\n"
      "  wire c [2];\n"
      "  wire s_t s;\n"
      "  logic x;\n"
      "  initial begin : blk\n"
      "    static logic y;\n"
      "  end\n"
      "endmodule\n"
      "module m;\n"
      "  wire b, en, one;\n"
      "  wire [1:0] two;\n"
      "  sub #(2) u(one, two);\n"
      "  sub #(2) a [2](one, two);\n"
      "  ",
      "endmodule\n",
      {{"u.io", true},
       {"u.vio[1]", true},
       {"u.vio", false},
       {"u.v[1]", true},
       {"u.v", false},
       {"u.p[1][0]", true},
       {"u.p[1]", false},
       {"u.c[1]", true},
       {"u.c", false},
       {"u.s.f", false},
       {"u.x", false},
       {"u.blk.y", false},
       {"a[1].v[0]", true},
       {"a[1].v", false}});
}

TEST(BidirectionalSwitchTerminals, AGenerateBlocksNetIsJudgedFromOutsideIt) {
  ExpectTerminalsJudged(
      "module m;\n"
      "  wire b, en;\n"
      "  if (1) begin : g\n"
      "    wire w;\n"
      "    wire [1:0] v;\n"
      "    logic x;\n"
      "  end\n"
      "  for (genvar i = 0; i < 2; i++) begin : f\n"
      "    wire [1:0][i:0] p;\n"
      "  end\n"
      "  ",
      "endmodule\n",
      {{"g.w", true},
       {"g.v[0]", true},
       {"g.v", false},
       {"g.x", false},
       {"f[1].p[1][0]", true},
       {"f[1].p[1]", false}});
}

TEST(BidirectionalSwitchTerminals, ANetNamedUpwardIsJudgedByItsBits) {
  ExpectTerminalsJudged(
      "module leaf;\n"
      "  wire b, en;\n"
      "  ",
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  wire [1:0] v;\n"
      "  leaf l();\n"
      "endmodule\n",
      {{"top.w", true},
       {"top.v[1]", true},
       {"top.v", false},
       {"$root.top.w", true},
       {"$root.top.v", false}});
}

TEST(BidirectionalSwitchTerminals, ANetOfAnInterfacePortIsJudgedByItsBits) {
  ExpectTerminalsJudged(
      "interface ifc;\n"
      "  wire w;\n"
      "  wire [1:0] v;\n"
      "endinterface\n"
      "module leaf(ifc i);\n"
      "  wire b, en;\n"
      "  ",
      "endmodule\n"
      "module top;\n"
      "  ifc x();\n"
      "  leaf l(.i(x));\n"
      "endmodule\n",
      {{"i.w", true}, {"i.v[0]", true}, {"i.v", false}});
}

TEST(BidirectionalSwitchTerminals, ADefparamWidensTheNetATerminalNames) {
  ExpectTerminalsJudged(
      "module leaf #(parameter int N = 1)(inout [N-1:0] p);\n"
      "  typedef logic [N-1:0] row_t;\n"
      "  wire [N-1:0] v;\n"
      "  wire row_t e [2];\n"
      "  wire [N-1:0] \\a.b ;\n"
      "  wire b, en;\n"
      "  for (genvar i = 0; i < 2; i++) begin : g\n"
      "    wire [(N-1)*i:0] q;\n"
      "  end\n"
      "  ",
      "endmodule\n"
      "module top;\n"
      "  wire [1:0] w;\n"
      "  leaf l(w);\n"
      "  defparam l.N = 2;\n"
      "endmodule\n",
      {{"v", false},
       {"p", false},
       {"e[1]", false},
       {"\\a.b ", false},
       {"g[1].q", false},
       {"g[1].q[0]", true},
       {"implied", true},
       {"v[0]", true},
       {"p[0]", true},
       {"\\a.b [0]", true},
       {"e[1][0]", true}});
}

TEST(BidirectionalSwitchTerminals, ADefparamWidensThePortAPortExpressionNames) {
  ExpectTerminalsJudged(
      "module leaf #(parameter int N = 1)(.x(p));\n"
      "  inout [N-1:0] p;\n"
      "  wire b, en;\n"
      "  ",
      "endmodule\n"
      "module top;\n"
      "  wire [1:0] w;\n"
      "  leaf l(.x(w));\n"
      "  defparam l.N = 2;\n"
      "endmodule\n",
      {{"p", false}, {"p[0]", true}});
}

std::string SwitchOnAnotherInstance(const std::string& terminal) {
  return "module sub;\n"
         "  wire v;\n"
         "endmodule\n"
         "module m;\n"
         "  wire b;\n"
         "  sub u [2]();\n"
         "  rtran r(" +
         terminal + ", b);\nendmodule\n";
}

TEST(BidirectionalSwitchTerminals, ANameThatFindsNothingIsNotJudgedByItsBits) {
  EXPECT_FALSE(
      ReportedSwitch(SwitchOnAnotherInstance("nosuch.v"), kSingleBit, 7));
  EXPECT_FALSE(
      ReportedSwitch("module m;\n"
                     "  wire [1:0] g_x;\n"
                     "  wire b;\n"
                     "  if (1) begin : g\n"
                     "    wire w;\n"
                     "  end\n"
                     "  rtran r(g.x, b);\n"
                     "endmodule\n",
                     kSingleBit, 7));
}

TEST(BidirectionalSwitchTerminals, AnInstanceSelectThatIsNotConstantIsNoNet) {
  ElabFixture f;
  ElaborateSrc(SwitchOnAnotherInstance("u[b].v"), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a primitive's output or inout terminal selects "
                            "with an expression that is not constant",
                            7, "A.8.5"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kSingleBit, 7, "28.8"));
}

constexpr ResistiveSwitch kResistiveArrays[] = {{"rtran r[1:0](", ");"},
                                                {"rtranif0 r[1:0](", ", en);"},
                                                {"rtranif1 r[1:0](", ", en);"}};

TEST(BidirectionalSwitchTerminals, EachSwitchOfAnArrayTakesItsOwnBit) {
  const std::string kOpen =
      "module sub;\n"
      "  wire [1:0] v;\n"
      "  logic [1:0] x;\n"
      "endmodule\n"
      "module m;\n"
      "  wire [1:0] v, w;\n"
      "  wire a, b, en;\n"
      "  logic [1:0] o;\n"
      "  sub u();\n"
      "  ";
  for (const auto& [kSwitch, kClose] : kResistiveArrays) {
    for (const char* terms :
         {"v, w", "a, w", "v[1:0], w", "{a, b}, w", "u.v, w"}) {
      EXPECT_TRUE(
          AcceptedSwitch(kOpen + kSwitch + terms + kClose + "\nendmodule\n"));
    }
    for (const char* terms : {"o, w", "w, o", "{a, o[0]}, w", "u.x, w"}) {
      EXPECT_TRUE(ReportedSwitch(
          kOpen + kSwitch + terms + kClose + "\nendmodule\n", kSingleBit, 10))
          << kSwitch << terms;
    }
  }
}

constexpr const char* kMixedNettypes =
    "bidirectional pass switch cannot connect a user-defined nettype to a "
    "built-in net";
constexpr const char* kResistiveNettype =
    "resistive bidirectional pass switch terminal cannot connect to a "
    "user-defined net type";

TEST(BidirectionalSwitchUdnt, ANettypesNetOfAnotherInstanceIsJudged) {
  const std::string kOpen =
      "package pk;\n"
      "  nettype logic nt;\n"
      "endpackage\n"
      "module sub;\n"
      "  pk::nt n;\n"
      "  wire w;\n"
      "endmodule\n"
      "module m;\n"
      "  pk::nt n;\n"
      "  wire a;\n"
      "  sub u();\n"
      "  ";
  EXPECT_TRUE(AcceptedSwitch(kOpen + "tran t(n, u.n);\nendmodule\n"));
  for (const char* mixed :
       {"tran t(u.n, a);", "tran t(a, u.n);", "tran t(n, u.w);"}) {
    EXPECT_TRUE(
        ReportedSwitch(kOpen + mixed + "\nendmodule\n", kMixedNettypes, 12))
        << mixed;
  }
  EXPECT_TRUE(ReportedSwitch(kOpen + "rtran r(u.n, n);\nendmodule\n",
                             kResistiveNettype, 12));
}

TEST(BidirectionalSwitchUdnt, ANettypesPortIsJudged) {
  const std::string kOpen =
      "package pk;\n"
      "  nettype logic nt;\n"
      "endpackage\n"
      "module m(inout pk::nt p, inout q);\n"
      "  pk::nt n;\n"
      "  wire a;\n"
      "  ";
  for (const char* like : {"tran t(p, n);", "tran t(q, a);"}) {
    EXPECT_TRUE(AcceptedSwitch(kOpen + like + "\nendmodule\n"));
  }
  for (const char* mixed : {"tran t(p, a);", "tran t(q, n);"}) {
    EXPECT_TRUE(
        ReportedSwitch(kOpen + mixed + "\nendmodule\n", kMixedNettypes, 7))
        << mixed;
  }
  EXPECT_TRUE(ReportedSwitch(kOpen + "rtran r(p, n);\nendmodule\n",
                             kResistiveNettype, 7));
}

}  // namespace
