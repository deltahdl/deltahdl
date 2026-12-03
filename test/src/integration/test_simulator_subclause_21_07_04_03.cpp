#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <vector>

#include "common/types.h"
#include "fixture_extended_vcd_from_source.h"
#include "fixture_vcd.h"
#include "fixture_vcd_dump_from_source.h"
#include "helpers_text_lines.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

namespace delta {
namespace {

class ExtendedVcdValueChangeSim : public ExtendedVcdFromSource {
 protected:
  std::string RunVcd(const std::string& dut_ports, const std::string& t_items,
                     const std::string& stimulus) {
    RunSource("module dut(" + dut_ports +
              ");\n"
              "endmodule\n"
              "module t;\n" +
              t_items +
              "  initial begin\n"
              "    $dumpports(u, \"dump2.dump\");\n" +
              stimulus +
              "  end\n"
              "endmodule\n");
    return DumpFile("dump2.dump");
  }

  static bool AllRecordsHaveTwoStrengthDigits(const std::string& content,
                                              const std::string& code) {
    std::string records = Records(content, code);
    if (records.empty()) return false;
    for (const auto& rec : Tokens(records)) {
      for (size_t i = rec.size() - 2; i < rec.size(); ++i) {
        if (rec[i] < '0' || rec[i] > '7') return false;
      }
    }
    return true;
  }

  static size_t FourStateRecords(const std::string& content) {
    auto defs = content.find("$enddefinitions");
    if (defs == std::string::npos) return 0;
    size_t n = 0;
    for (const auto& line : AllLines(content.substr(defs))) {
      if (!line.empty() &&
          std::string("01xzXZbBrR").find(line[0]) != std::string::npos) {
        ++n;
      }
    }
    return n;
  }
};

TEST_F(ExtendedVcdValueChangeSim, ScalarPortValueChangeFormFromDumpports) {
  auto content = RunVcd("input hi, input lo",
                        "  logic h = 1'b0;\n"
                        "  logic l = 1'b1;\n"
                        "  dut u(h, l);\n",
                        "    #10 h = 1'b1;\n"
                        "    #10 l = 1'b0;\n");
  auto hi = PortCode(content, "u", "hi");
  auto lo = PortCode(content, "u", "lo");
  EXPECT_NE(content.find("$var port 1 " + hi + " hi $end"), std::string::npos)
      << content;
  EXPECT_NE(content.find("$var port 1 " + lo + " lo $end"), std::string::npos)
      << content;
  EXPECT_EQ(StatesFor(content, hi), "DU") << content;
  EXPECT_EQ(StatesFor(content, lo), "UD") << content;
  EXPECT_TRUE(AllRecordsHaveTwoStrengthDigits(content, hi)) << content;
  EXPECT_TRUE(AllRecordsHaveTwoStrengthDigits(content, lo)) << content;
  EXPECT_EQ(FourStateRecords(content), 0u) << content;
}

TEST_F(ExtendedVcdValueChangeSim, WholeVectorPortValueChangeFromDumpports) {
  auto content = RunVcd("input [3:0] bus",
                        "  logic [3:0] v = 4'b0000;\n"
                        "  dut u(v);\n",
                        "    #10 v = 4'b1010;\n");
  auto code = PortCode(content, "u", "bus");
  EXPECT_NE(content.find("$var port [3:0] " + code + " bus $end"),
            std::string::npos)
      << content;
  EXPECT_EQ(StatesFor(After(content, "#10"), code), "UDUD") << content;
  EXPECT_TRUE(AllRecordsHaveTwoStrengthDigits(content, code)) << content;
  EXPECT_EQ(FourStateRecords(content), 0u) << content;
}

TEST_F(ExtendedVcdValueChangeSim, DeclaredModulePortsUseValueChangeForm) {
  RunSource(
      "module t(output o, output [3:0] bus);\n"
      "  assign o = 1'b1;\n"
      "  assign bus = 4'b0110;\n"
      "  initial $dumpports;\n"
      "endmodule\n");
  auto content = DumpFile("dumpports.vcd");
  EXPECT_NE(content.find("$var port [3:0] " + PortCode(content, "t", "bus") +
                         " bus $end"),
            std::string::npos)
      << content;
  EXPECT_NE(
      content.find("$var port 1 " + PortCode(content, "t", "o") + " o $end"),
      std::string::npos)
      << content;
  EXPECT_EQ(Checkpoint(content, "$dumpports", "t", "bus"), "LHHL66") << content;
  EXPECT_EQ(Checkpoint(content, "$dumpports", "t", "o"), "H06") << content;
}

TEST_F(ExtendedVcdValueChangeSim, PortIdentifierCodeIsMultiDigitInteger) {
  auto content = RunVcd(
      "input a0, input a1, input a2, input a3, input a4, input a5,\n"
      "           input a6, input a7, input a8, input a9, input b0",
      "  logic [10:0] v = 11'b0;\n"
      "  dut u(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9],\n"
      "        v[10]);\n",
      "    #10 v[10] = 1'b1;\n");
  auto code = PortCode(content, "u", "b0");
  ASSERT_GE(code.size(), 3u) << content;
  EXPECT_EQ(code[0], '<') << content;
  EXPECT_EQ(code.find_first_not_of("0123456789", 1), std::string::npos)
      << content;
  EXPECT_EQ(StatesFor(After(content, "#10"), code), "U") << content;
}

class ExtendedVcdValueChangeWriter : public VcdTestBase {};

TEST_F(ExtendedVcdValueChangeWriter, PortWithNoVariableHasNoValueChange) {
  {
    VcdWriter vcd(tmp_path_);
    vcd.SetExtended();
    vcd.SetExtendedPortNodes();
    vcd.WriteHeader("1ns");
    vcd.BeginScope("t");
    vcd.RegisterSignal(VcdSignalSpec{"bare", 1, nullptr});
    auto* held = arena_.Create<Variable>();
    held->value = MakeLogic4VecVal(arena_, 1, 1);
    vcd.RegisterSignal(VcdSignalSpec{"held", 1, held});
    vcd.EndScope();
    vcd.EndDefinitions();
    vcd.DumpAllValues();
  }
  auto content = ReadVcd();
  EXPECT_NE(content.find("$var port 1 <0 bare $end"), std::string::npos)
      << content;
  EXPECT_NE(content.find("$dumpports\np166 <1\n$end"), std::string::npos)
      << content;
  EXPECT_EQ(content.find(" <0\n"), std::string::npos) << content;
}

class ExtendedVcdStrengthFromSource : public VcdDumpFromSourceTestBase {
 protected:
  std::string RunPortDump(const std::string& body) {
    RunSource("module t;\n" + body +
              "  initial begin\n"
              "    $dumpports(, \"strengths.vcd\");\n"
              "    #1;\n"
              "  end\n"
              "endmodule\n");
    return DumpFile("strengths.vcd");
  }

  static std::string PortIdentifierCode(const std::string& content,
                                        const std::string& name) {
    for (const auto& line : Lines(content)) {
      auto fields = Tokens(line);
      if (fields.size() != 6 || fields[0] != "$var" || fields[1] != "port") {
        continue;
      }
      if (fields[4] == name) return fields[3];
    }
    return "";
  }

  static std::string PortRecord(const std::string& content,
                                const std::string& name) {
    std::string code = PortIdentifierCode(content, name);
    if (code.empty()) return "<no-$var-port-" + name + ">";
    std::string record = "<no-change-" + code + ">";
    for (const auto& line : Lines(content)) {
      auto fields = Tokens(line);
      if (fields.size() != 2 || fields[0][0] != 'p' || fields[1] != code) {
        continue;
      }
      std::string body = fields[0].substr(1);
      if (body.size() < 3) return "<malformed-" + fields[0] + ">";
      record =
          body.substr(0, body.size() - 2) + "|" + body.substr(body.size() - 2);
    }
    return record;
  }
};

TEST_F(ExtendedVcdStrengthFromSource, PullDrivenNetReportsThePullDigit) {
  auto content = RunPortDump(
      "  wire w;\n"
      "  assign (pull0, pull1) w = 1'b1;\n");
  EXPECT_EQ(PortRecord(content, "w"), "1|05") << content;
}

TEST_F(ExtendedVcdStrengthFromSource,
       TwoNetsAtDifferentStrengthsGetDifferentRecords) {
  auto content = RunPortDump(
      "  wire pu;\n"
      "  wire we;\n"
      "  assign (pull0, pull1) pu = 1'b1;\n"
      "  assign (weak0, weak1) we = 1'b1;\n");
  EXPECT_EQ(PortRecord(content, "pu"), "1|05") << content;
  EXPECT_EQ(PortRecord(content, "we"), "1|03") << content;
  EXPECT_NE(PortRecord(content, "pu"), PortRecord(content, "we")) << content;
}

TEST_F(ExtendedVcdStrengthFromSource, SupplyNetReportsTheSupplyDigit) {
  auto content = RunPortDump("  supply1 vdd;\n");
  EXPECT_EQ(PortRecord(content, "vdd"), "1|07") << content;
}

TEST_F(ExtendedVcdStrengthFromSource,
       ResolvedStrengthOfTwoDriversReachesTheRecord) {
  auto content = RunPortDump(
      "  wire w;\n"
      "  assign (pull0, pull1) w = 1'b0;\n"
      "  assign (weak0, weak1) w = 1'b1;\n");
  EXPECT_EQ(PortRecord(content, "w"), "0|50") << content;
}

TEST_F(ExtendedVcdStrengthFromSource, VectorBitsAtTwoLevelsBothReachTheRecord) {
  auto content = RunPortDump(
      "  wire [1:0] w;\n"
      "  assign w = 2'b01;\n");
  EXPECT_EQ(PortRecord(content, "w"), "01|66") << content;
}

TEST_F(ExtendedVcdStrengthFromSource,
       AmbiguousResolvedStrengthReportsTheStrongerBound) {
  auto content = RunPortDump(
      "  wire w;\n"
      "  assign (weak0, weak1) w = 1'b1;\n"
      "  assign (weak0, weak1) w = 1'b0;\n");
  EXPECT_EQ(PortRecord(content, "w"), "?|33") << content;
}

class StrengthDigitsOfRealPorts : public ExtendedVcdFromSource {
 protected:
  std::string RecordOf(const PortEnds& ends, const std::string& top = "") {
    auto content = RunEnds({ends}, "", top);
    return Checkpoint(content, "$dumpports", "u", "p0") + " | " + content;
  }
};

TEST_F(StrengthDigitsOfRealPorts, AnUndrivenPortIsHighImpedance) {
  EXPECT_EQ(RecordOf({"input", "", ""}).substr(0, 3), "Z00");
}

TEST_F(StrengthDigitsOfRealPorts, AWeakAssignmentGivesTheWeakDigit) {
  EXPECT_EQ(
      RecordOf({"output", "assign (weak0, weak1) @ = 1'b0", ""}).substr(0, 3),
      "L30");
}

TEST_F(StrengthDigitsOfRealPorts, APullAssignmentGivesThePullDigit) {
  EXPECT_EQ(
      RecordOf({"output", "assign (pull0, pull1) @ = 1'b1", ""}).substr(0, 3),
      "H05");
}

TEST_F(StrengthDigitsOfRealPorts, APullupGivesThePullDigit) {
  EXPECT_EQ(RecordOf({"output", "pullup (@)", ""}).substr(0, 3), "H05");
}

TEST_F(StrengthDigitsOfRealPorts, APlainAssignmentGivesTheStrongDigit) {
  EXPECT_EQ(RecordOf({"input", "", "assign @ = 1'b1"}).substr(0, 3), "U06");
}

TEST_F(StrengthDigitsOfRealPorts, DISABLED_ASupplyOneNetGivesTheSupplyDigit) {
  RunSource(
      "module dut(input i);\n"
      "endmodule\n"
      "module t;\n"
      "  supply1 vdd;\n"
      "  dut u(vdd);\n"
      "  initial $dumpports(u, \"sup.vcd\");\n"
      "endmodule\n");
  auto content = DumpFile("sup.vcd");
  EXPECT_EQ(Checkpoint(content, "$dumpports", "u", "i"), "U07") << content;
}

TEST_F(StrengthDigitsOfRealPorts, DISABLED_ASupplyZeroNetGivesTheSupplyDigit) {
  RunSource(
      "module dut(input i);\n"
      "endmodule\n"
      "module t;\n"
      "  supply0 gnd;\n"
      "  dut u(gnd);\n"
      "  initial $dumpports(u, \"sup.vcd\");\n"
      "endmodule\n");
  auto content = DumpFile("sup.vcd");
  EXPECT_EQ(Checkpoint(content, "$dumpports", "u", "i"), "D70") << content;
}

TEST_F(StrengthDigitsOfRealPorts, DISABLED_TriregChargeGivesTheChargeDigits) {
  RunSource(
      "module dut(output trireg (small) ts, output trireg (medium) tm,\n"
      "           output trireg (large) tl);\n"
      "  logic en = 1'b1;\n"
      "  assign ts = en ? 1'b0 : 1'bz;\n"
      "  assign tm = en ? 1'b1 : 1'bz;\n"
      "  assign tl = en ? 1'b0 : 1'bz;\n"
      "endmodule\n"
      "module t;\n"
      "  wire ts, tm, tl;\n"
      "  dut u(ts, tm, tl);\n"
      "  initial begin\n"
      "    $dumpports(u, \"charge.vcd\");\n"
      "    #1 u.en = 1'b0;\n"
      "    #1 $dumpportsall(\"charge.vcd\");\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n");
  auto content = DumpFile("charge.vcd");
  EXPECT_EQ(Checkpoint(content, "$dumpportsall", "u", "ts"), "L10") << content;
  EXPECT_EQ(Checkpoint(content, "$dumpportsall", "u", "tm"), "H02") << content;
  EXPECT_EQ(Checkpoint(content, "$dumpportsall", "u", "tl"), "L40") << content;
}

}  // namespace
}  // namespace delta
