#include <gtest/gtest.h>

#include <cstddef>
#include <map>
#include <string>
#include <vector>

#include "fixture_extended_vcd_from_source.h"
#include "fixture_vcd_dump_from_source.h"
#include "helpers_text_lines.h"
#include "helpers_vcd_file_form.h"
#include "model_vcd_token_grammar.h"

namespace delta {
namespace {

class ExtendedVcdFileFormat : public ExtendedVcdFromSource {
 protected:
  static std::string Design(const std::string& items,
                            const std::string& stimulus) {
    return "module dut(input a, input [3:0] v);\n"
           "endmodule\n"
           "module t;\n"
           "  logic a = 1'b0;\n"
           "  logic [3:0] v = 4'b0000;\n"
           "  dut u(a, v);\n" +
           items + "  initial begin\n" + stimulus +
           "  end\n"
           "endmodule\n";
  }

  std::string RunVcd(const std::string& items, const std::string& stimulus) {
    RunSource(Design(items, stimulus));
    return DumpFile("dump2.dump");
  }

  std::string RunVcd(const std::string& stimulus) {
    return RunVcd("", stimulus);
  }
};

const char kOpen[] = "    $dumpports(u, \"dump2.dump\");\n";

size_t CountSectionOpeners(const std::vector<std::string>& toks) {
  const char* openers[] = {
      "$date",      "$version",      "$timescale",    "$scope",
      "$var",       "$upscope",      "$comment",      "$enddefinitions",
      "$dumpvars",  "$dumpall",      "$dumpoff",      "$dumpon",
      "$dumpports", "$dumpportsall", "$dumpportsoff", "$dumpportson",
      "$vcdclose"};
  size_t opened = 0;
  for (const char* kw : openers) opened += CountToken(toks, kw);
  return opened;
}

TEST_F(ExtendedVcdFileFormat, DeclarationCommandsStandApartAsTokens) {
  auto content = RunVcd(std::string(kOpen) + "    #10 a = 1'b1;\n");
  auto toks = Tokens(content);
  for (const char* kw :
       {"$date", "$version", "$timescale", "$scope", "$upscope"}) {
    EXPECT_GE(CountToken(toks, kw), 1u) << kw << "\n" << content;
  }
  EXPECT_EQ(CountToken(toks, "$enddefinitions"), 1u) << content;
  size_t vars = 0;
  for (size_t i = 0; i < toks.size(); ++i) {
    if (toks[i] != "$var") continue;
    ++vars;
    ASSERT_LT(i + 5, toks.size()) << content;
    EXPECT_EQ(toks[i + 5], "$end") << content;
  }
  EXPECT_GE(vars, 2u) << content;
  EXPECT_TRUE(NoFusedCommands(toks)) << content;
}

void ExpectCommandsStandApart(const std::string& content,
                              const std::vector<std::string>& keywords) {
  auto toks = Tokens(content);
  for (const auto& kw : keywords) {
    EXPECT_EQ(CountToken(toks, kw), 1u) << kw << "\n" << content;
  }
  ExpectSimulationTimesAreBareDecimals(toks);
  EXPECT_EQ(content.find("$end$"), std::string::npos) << content;
  EXPECT_TRUE(NoFusedCommands(toks)) << content;
}

TEST_F(ExtendedVcdFileFormat, SimulationCommandsStandApartAsTokens) {
  auto content = RunVcd(std::string(kOpen) +
                        "    #10 a = 1'b1;\n"
                        "    #10 $dumpportsall;\n"
                        "    #10 a = 1'b0;\n");
  ExpectCommandsStandApart(content, {"$dumpports", "$dumpportsall"});
}

TEST_F(ExtendedVcdFileFormat,
       DISABLED_SuspendAndResumeSectionsLeaveCommandsApart) {
  auto content = RunVcd(std::string(kOpen) +
                        "    #10 a = 1'b1;\n"
                        "    #10 $dumpportsall;\n"
                        "    #10 $dumpportsoff;\n"
                        "    #10 $dumpportson;\n"
                        "    #10 a = 1'b0;\n");
  ExpectCommandsStandApart(content, {"$dumpports", "$dumpportsall",
                                     "$dumpportsoff", "$dumpportson"});
}

TEST_F(ExtendedVcdFileFormat, ValueChangeCommandsSeparatedFromNeighbors) {
  auto content =
      RunVcd(std::string(kOpen) + "    #10 begin a = 1'b1; v = 4'b1010; end\n");
  EXPECT_TRUE(HasLine(AllLines(content), "#10")) << content;
  EXPECT_EQ(StatesFor(After(content, "#10"), PortCode(content, "u", "a")), "U")
      << content;
  EXPECT_EQ(StatesFor(After(content, "#10"), PortCode(content, "u", "v")),
            "UDUD")
      << content;
}

TEST_F(ExtendedVcdFileFormat, WhitespaceTokenizationRecoversCommandStructure) {
  auto content = RunVcd(std::string(kOpen) +
                        "    #10 a = 1'b1;\n"
                        "    #10 $dumpportsall;\n"
                        "    #10 $dumpportsoff;\n"
                        "    #10 $dumpportson;\n");
  auto toks = Tokens(content);
  ASSERT_FALSE(toks.empty());
  EXPECT_EQ(CountToken(toks, "$end"), CountSectionOpeners(toks)) << content;
  for (size_t i = 0; i + 1 < toks.size(); ++i) {
    if (toks[i] == "$upscope" || toks[i] == "$enddefinitions") {
      EXPECT_EQ(toks[i + 1], "$end") << "after " << toks[i] << "\n" << content;
    }
  }
}

TEST_F(ExtendedVcdFileFormat, DumperInsertedCommentIsSeparatedCommand) {
  auto content = RunVcd(std::string(kOpen) +
                        "    #10 v = 4'b1001;\n"
                        "    #10 $dumpportslimit(1);\n");
  auto toks = Tokens(content);
  EXPECT_EQ(CountToken(toks, "$comment"), 1u) << content;
  EXPECT_TRUE(NoFusedCommands(toks)) << content;
  EXPECT_EQ(CountToken(toks, "$end"), CountSectionOpeners(toks)) << content;
}

TEST_F(ExtendedVcdFileFormat, CloseCommandJoinsFileAsSeparatedSection) {
  auto content = RunVcd(std::string(kOpen) + "    #10 a = 1'b1;\n");
  auto toks = Tokens(content);
  EXPECT_EQ(CountToken(toks, "$vcdclose"), 1u) << content;
  EXPECT_TRUE(NoFusedCommands(toks)) << content;
  EXPECT_EQ(CountToken(toks, "$end"), CountSectionOpeners(toks)) << content;
  ExpectSimulationTimesAreBareDecimals(toks);
}

TEST_F(ExtendedVcdFileFormat, TaskBodyProducedCommandsKeepSeparation) {
  auto content = RunVcd(
      "  task start_dump;\n"
      "    $dumpports(u, \"dump2.dump\");\n"
      "  endtask\n",
      "    start_dump;\n"
      "    #10 a = 1'b1;\n");
  auto toks = Tokens(content);
  EXPECT_EQ(CountToken(toks, "$dumpports"), 1u) << content;
  EXPECT_EQ(CountToken(toks, "$enddefinitions"), 1u) << content;
  EXPECT_TRUE(NoFusedCommands(toks)) << content;
}

TEST_F(ExtendedVcdFileFormat, AlwaysProducedCommandsKeepSeparation) {
  auto content = RunVcd(
      "  logic go = 1'b0;\n"
      "  always @(posedge go) $dumpports(u, \"dump2.dump\");\n",
      "    #5 go = 1'b1;\n"
      "    #10 a = 1'b1;\n");
  auto toks = Tokens(content);
  EXPECT_EQ(CountToken(toks, "$dumpports"), 1u) << content;
  EXPECT_GE(CountToken(toks, "#15"), 1u) << content;
  EXPECT_TRUE(NoFusedCommands(toks)) << content;
  EXPECT_EQ(CountToken(toks, "$end"), CountSectionOpeners(toks)) << content;
}

std::vector<std::string> CommandSkeleton(const std::string& content) {
  static const std::map<std::string, std::string> kFourStateName = {
      {"$dumpports", "$dumpvars"},
      {"$dumpportsall", "$dumpall"},
      {"$dumpportsoff", "$dumpoff"},
      {"$dumpportson", "$dumpon"}};
  std::vector<std::string> skeleton;
  bool skipping = false;
  for (const auto& t : Tokens(content)) {
    if (t.size() < 2 || t[0] != '$' || t.find('(') != std::string::npos) {
      continue;
    }
    if (t == "$var" || t == "$scope" || t == "$upscope" || t == "$vcdclose") {
      skipping = true;
      continue;
    }
    if (t == "$end" && skipping) {
      skipping = false;
      continue;
    }
    auto renamed = kFourStateName.find(t);
    skeleton.push_back(renamed == kFourStateName.end() ? t : renamed->second);
  }
  return skeleton;
}

TEST_F(ExtendedVcdFileFormat, ExtendedFileSharesFourStateCommandStructure) {
  RunSource(Design("",
                   "    $dumpfile(\"dump1.dump\");\n"
                   "    $dumpvars(0, u);\n" +
                       std::string(kOpen) +
                       "    #10 begin a = 1'b1; v = 4'b1010; end\n"
                       "    #10 $dumpall;\n"
                       "    $dumpportsall;\n"));
  auto four_state = DumpFile("dump1.dump");
  auto extended = DumpFile("dump2.dump");
  auto toks4 = Tokens(four_state);
  auto tokse = Tokens(extended);
  ASSERT_GE(CountToken(toks4, "$var"), 2u) << four_state;
  ASSERT_GE(CountToken(tokse, "$var"), 2u) << extended;
  EXPECT_TRUE(NoFusedCommands(toks4)) << four_state;
  EXPECT_TRUE(NoFusedCommands(tokse)) << extended;
  EXPECT_EQ(CountToken(toks4, "$end"), CountSectionOpeners(toks4))
      << four_state;
  EXPECT_EQ(CountToken(tokse, "$end"), CountSectionOpeners(tokse)) << extended;
  EXPECT_EQ(CommandSkeleton(extended), CommandSkeleton(four_state))
      << extended << four_state;
}

TEST_F(ExtendedVcdFileFormat, FileIsPlainLineOrientedText) {
  auto content = RunVcd(std::string(kOpen) +
                        "    #10 v = 4'bxz01;\n"
                        "    #10 a = 1'bx;\n"
                        "    #10 a = 1'bz;\n");
  ASSERT_FALSE(content.empty());
  EXPECT_EQ(StatesFor(After(content, "#10"), PortCode(content, "u", "v")),
            "NZDU")
      << content;
  EXPECT_EQ(StatesFor(After(content, "#20"), PortCode(content, "u", "a")), "NZ")
      << content;
  EXPECT_EQ(content.back(), '\n');
  ExpectFileIsAsciiText(content);
}

class ExtendedVcdFormatChosenByTheSource : public VcdDumpFromSourceTestBase {
 protected:
  static std::string DesignCalling(const std::string& tasks) {
    return "module t;\n"
           "  logic [3:0] bus;\n"
           "  logic clk;\n"
           "  initial begin\n"
           "    bus = 4'b0000;\n"
           "    clk = 1'b0;\n" +
           tasks +
           "    #10 clk = 1'b1;\n"
           "    #10 bus = 4'b1010;\n"
           "  end\n"
           "endmodule\n";
  }
};

std::string PortValueChangeRecord(const std::string& line) {
  if (line.empty() || line[0] != 'p') return "";
  auto space = line.find(' ');
  if (space == std::string::npos || space < 4U) return "";
  if (line.compare(space + 1, 1, "<") != 0) return "";
  return line.substr(0, space - 2) + line.substr(space);
}

std::string PortValueChanges(const std::string& content) {
  std::string joined;
  for (const auto& line : Lines(content)) {
    auto record = PortValueChangeRecord(line);
    if (record.empty()) continue;
    if (!joined.empty()) joined += ' ';
    joined += record;
  }
  return joined;
}

TEST_F(ExtendedVcdFormatChosenByTheSource,
       DumpportsWritesPortNodesAndPortValues) {
  RunSource(DesignCalling("    $dumpports(, \"portdump.vcd\");\n"));

  auto content = DumpFile("portdump.vcd");
  EXPECT_NE(content.find("$var port [3:0] <0 bus $end"), std::string::npos);
  EXPECT_NE(content.find("$var port 1 <1 clk $end"), std::string::npos);
  auto changes = PortValueChanges(content);
  EXPECT_NE(changes.find("p0000 <0"), std::string::npos);
  EXPECT_NE(changes.find("p1010 <0"), std::string::npos);
  EXPECT_NE(changes.find("p0 <1"), std::string::npos);
  EXPECT_NE(changes.find("p1 <1"), std::string::npos);
}

TEST_F(ExtendedVcdFormatChosenByTheSource,
       DumpvarsWritesNeitherPortNodesNorPortValues) {
  RunSource(
      DesignCalling("    $dumpfile(\"vardump.vcd\");\n"
                    "    $dumpvars;\n"));

  auto content = DumpFile("vardump.vcd");
  EXPECT_NE(content.find("$var reg 4 ! bus $end"), std::string::npos);
  EXPECT_TRUE(HasLine(Lines(content), "$dumpvars"));
  EXPECT_EQ(content.find("$var port"), std::string::npos);
  EXPECT_EQ(PortValueChanges(content), "");
}

TEST_F(ExtendedVcdFormatChosenByTheSource,
       DumpportsKeysItsCheckpointWithTheExtendedKeyword) {
  RunSource(DesignCalling("    $dumpports(, \"portdump.vcd\");\n"));

  auto lines = Lines(DumpFile("portdump.vcd"));
  EXPECT_TRUE(HasLine(lines, "$dumpports"));
  EXPECT_FALSE(HasLine(lines, "$dumpvars"));
}

}  // namespace
}  // namespace delta
