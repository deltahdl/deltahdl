#include <gtest/gtest.h>

#include <cstddef>
#include <filesystem>
#include <string>
#include <vector>

#include "fixture_extended_vcd_from_source.h"
#include "helpers_text_lines.h"
#include "helpers_vcd_file_form.h"
#include "simulator/vcd_dump_state.h"

namespace delta {
namespace {

class CreatingExtendedVcd : public ExtendedVcdFromSource {
 protected:
  static std::string Design(const std::string& dut_items,
                            const std::string& stimulus) {
    return "module dut(input a, output b);\n"
           "  assign b = a;\n" +
           dut_items +
           "endmodule\n"
           "module t;\n"
           "  logic a;\n"
           "  wire b;\n"
           "  dut u(a, b);\n"
           "  initial begin\n" +
           stimulus +
           "  end\n"
           "endmodule\n";
  }

  std::string RunVcd(const std::string& src) {
    RunSource(src);
    return DumpFile("dump2.dump");
  }

  std::string RunVcd(const std::string& dut_items,
                     const std::string& stimulus) {
    return RunVcd(Design(dut_items, stimulus));
  }
};

const char kCallAtStart[] = "  initial $dumpports(, \"dump2.dump\");\n";

bool NoFusedCommands(const std::vector<std::string>& toks) {
  for (const auto& t : toks) {
    if (t.find('$', 1) != std::string::npos) return false;
  }
  return true;
}

TEST_F(CreatingExtendedVcd, InsertTaskAndRunSimulationProducesDumpFile) {
  auto content = RunVcd(kCallAtStart,
                        "    a = 1'b0;\n"
                        "    #10 a = 1'b1;\n");
  EXPECT_EQ(content.rfind("$date", 0), 0u) << content;
  EXPECT_NE(content.find("$enddefinitions"), std::string::npos) << content;
  EXPECT_EQ(StatesFor(After(content, "#10"), PortCode(content, "u", "a")), "U")
      << content;
  EXPECT_EQ(StatesFor(After(content, "#10"), PortCode(content, "u", "b")), "H")
      << content;
}

TEST_F(CreatingExtendedVcd, InsertedTaskDefinesDumpFileName) {
  RunVcd(kCallAtStart,
         "    a = 1'b0;\n"
         "    #10 a = 1'b1;\n");
  EXPECT_EQ(f_.ctx.Vcd().GetDumpportsFileName(), "dump2.dump");
  EXPECT_EQ(NamesWritten(), "dump2.dump");
}

TEST_F(CreatingExtendedVcd, HeaderThenNodeInfoThenValueChanges) {
  auto content = RunVcd(kCallAtStart,
                        "    a = 1'b0;\n"
                        "    #10 a = 1'b1;\n");
  ExpectHeaderThenDefinitionsThenValueChanges(
      content, "$var port 1 " + PortCode(content, "u", "a") + " a $end",
      "\n#10\n");
  EXPECT_EQ(StatesFor(After(content, "#10"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(CreatingExtendedVcd, ValueChangesForAllSpecifiedPorts) {
  auto content = RunVcd(
      "module dut(input a, input [3:0] n);\n"
      "  initial $dumpports(, \"dump2.dump\");\n"
      "endmodule\n"
      "module t;\n"
      "  logic a = 1'b0;\n"
      "  logic [3:0] v = 4'b0000;\n"
      "  dut u(a, v);\n"
      "  initial begin\n"
      "    #10 a = 1'b1;\n"
      "    #10 v = 4'b1010;\n"
      "  end\n"
      "endmodule\n");
  auto a = PortCode(content, "u", "a");
  auto n = PortCode(content, "u", "n");
  EXPECT_NE(content.find("$var port 1 " + a + " a $end"), std::string::npos)
      << content;
  EXPECT_NE(content.find("$var port [3:0] " + n + " n $end"), std::string::npos)
      << content;
  EXPECT_EQ(StatesFor(After(content, "#10"), a), "U") << content;
  EXPECT_EQ(StatesFor(After(content, "#20"), n), "UDUD") << content;
}

TEST_F(CreatingExtendedVcd, TaskInsertedInTaskBodyStillCreatesFile) {
  auto content = RunVcd(
      "  task start_dump;\n"
      "    $dumpports(, \"dump2.dump\");\n"
      "  endtask\n"
      "  initial start_dump;\n",
      "    a = 1'b0;\n"
      "    #10 a = 1'b1;\n");
  auto a = PortCode(content, "u", "a");
  EXPECT_NE(content.find("$timescale"), std::string::npos) << content;
  EXPECT_NE(content.find("$var port 1 " + a + " a $end"), std::string::npos)
      << content;
  EXPECT_NE(content.find("$enddefinitions"), std::string::npos) << content;
  EXPECT_EQ(StatesFor(After(content, "#10"), a), "U") << content;
}

TEST_F(CreatingExtendedVcd, InheritedFreeFormatCommandSeparation) {
  auto content = RunVcd(kCallAtStart,
                        "    a = 1'b0;\n"
                        "    #10 a = 1'b1;\n"
                        "    #10 a = 1'b0;\n");
  auto toks = Tokens(content);
  ASSERT_FALSE(toks.empty());
  EXPECT_TRUE(NoFusedCommands(toks));
  const char* openers[] = {"$date",           "$version",   "$timescale",
                           "$scope",          "$var",       "$upscope",
                           "$enddefinitions", "$dumpports", "$vcdclose"};
  size_t opened = 0;
  for (const char* kw : openers) {
    size_t n = CountToken(toks, kw);
    EXPECT_GE(n, 1u) << kw << " missing as a standalone token";
    opened += n;
  }
  EXPECT_EQ(CountToken(toks, "$end"), opened);
  for (const auto& t : toks) {
    if (t[0] != '#') continue;
    ASSERT_GT(t.size(), 1u) << "bare # token";
    for (size_t i = 1; i < t.size(); ++i) {
      ASSERT_TRUE(t[i] >= '0' && t[i] <= '9')
          << "simulation time fused with another command: " << t;
    }
  }
}

TEST_F(CreatingExtendedVcd, ExtendedDumpFileIsAsciiText) {
  auto content = RunVcd(
      "module dut(input s, input [7:0] v);\n"
      "  initial $dumpports(, \"dump2.dump\");\n"
      "endmodule\n"
      "module t;\n"
      "  logic s = 1'b0;\n"
      "  logic [7:0] v = 8'b00000000;\n"
      "  dut u(s, v);\n"
      "  initial begin\n"
      "    #10 v = 8'b10xz01zx;\n"
      "    #10 s = 1'bx;\n"
      "    #10 s = 1'bz;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_FALSE(content.empty());
  EXPECT_EQ(StatesFor(After(content, "#10"), PortCode(content, "u", "v")),
            "UDNZDUZN")
      << content;
  EXPECT_EQ(StatesFor(After(content, "#20"), PortCode(content, "u", "s")), "NZ")
      << content;
  ExpectFileIsAsciiText(content);
}

TEST_F(CreatingExtendedVcd, TaskReachedFromAlwaysProcessStillCreatesFile) {
  auto content = RunVcd(
      "  logic go = 1'b0;\n"
      "  initial #5 go = 1'b1;\n"
      "  always @(posedge go) $dumpports(, \"dump2.dump\");\n",
      "    a = 1'b0;\n"
      "    #15 a = 1'b1;\n");
  auto p_defs_end = content.find("$enddefinitions");
  ASSERT_NE(p_defs_end, std::string::npos) << content;
  EXPECT_NE(content.find("\n$dumpports\n", p_defs_end), std::string::npos)
      << content;
  EXPECT_LT(content.find("\n#5\n"), content.find("\n$dumpports\n")) << content;
  EXPECT_EQ(StatesFor(After(content, "#15"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(CreatingExtendedVcd, DeclarationInitializedVariablesDumpedThroughFlow) {
  auto content = RunVcd(
      "module dut(input a, input [3:0] n);\n"
      "  initial $dumpports(, \"dump2.dump\");\n"
      "endmodule\n"
      "module t;\n"
      "  logic a = 1'b0;\n"
      "  logic [3:0] v = 4'b0011;\n"
      "  dut u(a, v);\n"
      "  initial #10 v = 4'b1100;\n"
      "endmodule\n");
  auto checkpoint = Section(content, "$dumpports");
  EXPECT_EQ(StatesFor(checkpoint, PortCode(content, "u", "a")), "D") << content;
  EXPECT_EQ(StatesFor(checkpoint, PortCode(content, "u", "n")), "DDUU")
      << content;
  EXPECT_EQ(StatesFor(After(content, "#10"), PortCode(content, "u", "n")),
            "UUDD")
      << content;
}

TEST_F(CreatingExtendedVcd, WithoutInsertedTaskNoFileIsWritten) {
  RunSource(Design("",
                   "    a = 1'b0;\n"
                   "    #10 a = 1'b1;\n"));
  EXPECT_FALSE(std::filesystem::exists("dump2.dump"));
  EXPECT_EQ(NamesWritten(), "");
}

}  // namespace
}  // namespace delta
