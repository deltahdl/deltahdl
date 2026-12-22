#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <vector>

#include "fixture_extended_vcd_from_source.h"

namespace delta {
namespace {

class ExtendedVcdStateCharacterSim : public ExtendedVcdFromSource {
 protected:
  std::string RunInstance(const std::string& modules,
                          const std::string& t_items,
                          const std::string& scope) {
    RunSource(modules + "module t;\n" + t_items + "  initial $dumpports(" +
              scope +
              ", \"states.vcd\");\n"
              "endmodule\n");
    return DumpFile("states.vcd");
  }

  std::string RunTop(const std::string& top) {
    RunSource(top);
    return DumpFile("dumpports.vcd");
  }

  static std::string OpeningStates(const std::string& content,
                                   const std::string& scope,
                                   const std::string& port) {
    return StatesFor(Section(content, "$dumpports"),
                     PortCode(content, scope, port));
  }
};

TEST_F(ExtendedVcdStateCharacterSim, EachVectorBitSelectsAStateCharacter) {
  auto content = RunInstance(
      "module dut(output [3:0] bus);\n"
      "  assign bus = 4'b10xz;\n"
      "endmodule\n",
      "  wire [3:0] w;\n"
      "  dut u(w);\n",
      "u");
  EXPECT_EQ(OpeningStates(content, "u", "bus"), "HLXT") << content;
}

TEST_F(ExtendedVcdStateCharacterSim, HeaderOutputPortLowSelectsOutputLow) {
  auto content = RunTop(
      "module t(output o);\n"
      "  assign o = 1'b0;\n"
      "  initial $dumpports;\n"
      "endmodule\n");
  EXPECT_EQ(OpeningStates(content, "t", "o"), "L") << content;
}

TEST_F(ExtendedVcdStateCharacterSim, HeaderOutputPortHighSelectsOutputHigh) {
  auto content = RunTop(
      "module t(output o);\n"
      "  assign o = 1'b1;\n"
      "  initial $dumpports;\n"
      "endmodule\n");
  EXPECT_EQ(OpeningStates(content, "t", "o"), "H") << content;
}

TEST_F(ExtendedVcdStateCharacterSim, InputPortHighSelectsInputHigh) {
  auto content = RunInstance(
      "module s(input i);\n"
      "endmodule\n",
      "  logic a = 1'b1;\n"
      "  s k1(.i(a));\n",
      "k1");
  EXPECT_EQ(OpeningStates(content, "k1", "i"), "U") << content;
}

TEST_F(ExtendedVcdStateCharacterSim, ConcatenatedPortMembersAreInputPorts) {
  auto content = RunInstance(
      "module addbit({A, b}, ci);\n"
      "  input A, b, ci;\n"
      "endmodule\n",
      "  logic x = 1'b1;\n"
      "  logic y = 1'b0;\n"
      "  logic z = 1'b1;\n"
      "  addbit u({x, y}, z);\n",
      "u");
  EXPECT_EQ(OpeningStates(content, "u", "A"), "U") << content;
  EXPECT_EQ(OpeningStates(content, "u", "b"), "D") << content;
  EXPECT_EQ(OpeningStates(content, "u", "ci"), "U") << content;
}

TEST_F(ExtendedVcdStateCharacterSim, OutputWithTwoActiveDriversIsLowercase) {
  auto content = RunInstance(
      "module s(output hi, output lo);\n"
      "  assign hi = 1'b1;\n"
      "  assign hi = 1'b1;\n"
      "  assign lo = 1'b0;\n"
      "  assign lo = 1'b0;\n"
      "endmodule\n",
      "  wire wa, wb;\n"
      "  s k1(.hi(wa), .lo(wb));\n",
      "k1");
  EXPECT_EQ(OpeningStates(content, "k1", "hi"), "h") << content;
  EXPECT_EQ(OpeningStates(content, "k1", "lo"), "l") << content;
}

TEST_F(ExtendedVcdStateCharacterSim, InputWithTwoActiveDriversIsLowercase) {
  auto content = RunInstance(
      "module s(input hi, input lo);\n"
      "endmodule\n",
      "  wire wa, wb;\n"
      "  assign wa = 1'b1;\n"
      "  assign wa = 1'b1;\n"
      "  assign wb = 1'b0;\n"
      "  assign wb = 1'b0;\n"
      "  s k1(.hi(wa), .lo(wb));\n",
      "k1");
  EXPECT_EQ(OpeningStates(content, "k1", "hi"), "u") << content;
  EXPECT_EQ(OpeningStates(content, "k1", "lo"), "d") << content;
}

TEST_F(ExtendedVcdStateCharacterSim,
       AnInoutsOutsideEndUnknownFromTwoDriversPicksC) {
  auto content = RunInstance(
      "module m0(inout p);\n"
      "  assign p = 1'b0;\n"
      "endmodule\n",
      "  wire wf;\n"
      "  assign wf = 1'b0;\n"
      "  assign wf = 1'b1;\n"
      "  m0 kf(.p(wf));\n",
      "kf");
  EXPECT_EQ(OpeningStates(content, "kf", "p"), "C") << content;
}

struct StateCase {
  const char* direction;
  const char* inside;
  const char* outside;
  char state;
};

const StateCase kEveryStateCharacter[] = {
    {"input", "", "assign @ = 1'b0", 'D'},
    {"input", "", "assign @ = 1'b1", 'U'},
    {"input", "", "assign @ = 1'bx", 'N'},
    {"input", "", "assign @ = 1'bz", 'Z'},
    {"inout", "assign (weak0, weak1) @ = 1'b0", "assign @ = 1'b0", 'd'},
    {"inout", "assign (weak0, weak1) @ = 1'b1", "assign @ = 1'b1", 'u'},
    {"output", "assign @ = 1'b0", "", 'L'},
    {"output", "assign @ = 1'b1", "", 'H'},
    {"output", "assign @ = 1'bx", "", 'X'},
    {"output", "assign @ = 1'bz", "", 'T'},
    {"inout", "assign @ = 1'b0", "assign (weak0, weak1) @ = 1'b0", 'l'},
    {"inout", "assign @ = 1'b1", "assign (weak0, weak1) @ = 1'b1", 'h'},
    {"inout", "assign @ = 1'b0", "assign @ = 1'b0", '0'},
    {"inout", "assign @ = 1'b1", "assign @ = 1'b1", '1'},
    {"inout", "assign @ = 1'bx", "assign @ = 1'bx", '?'},
    {"inout", "", "", 'F'},
    {"inout", "assign @ = 1'b1", "assign @ = 1'b0", 'A'},
    {"inout", "assign @ = 1'bx", "assign @ = 1'b0", 'a'},
    {"inout", "assign @ = 1'b0", "assign @ = 1'b1", 'B'},
    {"inout", "assign @ = 1'bx", "assign @ = 1'b1", 'b'},
    {"inout", "assign @ = 1'b0", "assign @ = 1'bx", 'C'},
    {"inout", "assign @ = 1'b1", "assign @ = 1'bx", 'c'},
    {"inout", "assign @ = 1'bz", "assign @ = 1'bz", 'f'},
    {"inout", "", "assign @ = 1'b0", 'D'},
    {"inout", "assign @ = 1'bz", "assign @ = 1'b1", 'U'},
    {"inout", "", "assign @ = 1'bx", 'N'},
    {"inout", "assign @ = 1'b0", "assign @ = 1'bz", 'L'},
    {"inout", "assign @ = 1'b1", "", 'H'},
    {"inout", "assign @ = 1'bx", "", 'X'},
    {"inout", "", "assign @ = 1'b0; assign @ = 1'b0", 'd'},
    {"inout", "assign @ = 1'b1; assign @ = 1'b1", "", 'h'},
};

class StateCharactersOfRealPorts : public ExtendedVcdFromSource {};

TEST_F(StateCharactersOfRealPorts, EachStateComesFromThePortsTwoEnds) {
  std::vector<PortEnds> ports;
  for (const auto& entry : kEveryStateCharacter) {
    ports.push_back({entry.direction, entry.inside, entry.outside});
  }
  auto content = RunEnds(ports);
  for (size_t i = 0; i < ports.size(); ++i) {
    std::string port = "p" + std::to_string(i);
    auto record = Checkpoint(content, "$dumpports", "u", port);
    EXPECT_EQ(record.substr(0, 1),
              std::string(1, kEveryStateCharacter[i].state))
        << port << " " << ports[i].direction << " inside '" << ports[i].inside
        << "' outside '" << ports[i].outside << "'\n"
        << content;
  }
}

TEST_F(StateCharactersOfRealPorts,
       AnInputChangeIsWrittenWithTheInputCharacters) {
  RunSource(
      "module dut(input i);\n"
      "endmodule\n"
      "module t;\n"
      "  logic v = 1'b0;\n"
      "  dut u(v);\n"
      "  initial begin\n"
      "    $dumpports(u, \"in.vcd\");\n"
      "    #1 v = 1'b1;\n"
      "    #1 v = 1'bx;\n"
      "    #1 v = 1'bz;\n"
      "    #1 v = 1'b0;\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n");
  auto content = DumpFile("in.vcd");
  EXPECT_EQ(StatesFor(content, PortCode(content, "u", "i")), "DUNZD")
      << content;
}

TEST_F(StateCharactersOfRealPorts,
       AnOutputChangeIsWrittenWithTheOutputCharacters) {
  RunSource(
      "module dut(output o);\n"
      "  logic v = 1'b0;\n"
      "  assign o = v;\n"
      "  initial begin\n"
      "    #1 v = 1'b1;\n"
      "    #1 v = 1'bx;\n"
      "    #1 v = 1'bz;\n"
      "    #1 v = 1'b0;\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  wire o;\n"
      "  dut u(o);\n"
      "  initial begin\n"
      "    $dumpports(u, \"out.vcd\");\n"
      "    #6;\n"
      "  end\n"
      "endmodule\n");
  auto content = DumpFile("out.vcd");
  EXPECT_EQ(StatesFor(content, PortCode(content, "u", "o")), "LHXTL")
      << content;
}

}  // namespace
}  // namespace delta
