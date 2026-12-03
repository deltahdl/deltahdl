#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <set>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_extended_vcd_from_source.h"
#include "helpers_text_lines.h"

namespace delta {
namespace {

bool IsKeyword(const std::string& tok) {
  return tok.size() > 1 && tok[0] == '$' &&
         std::all_of(tok.begin() + 1, tok.end(),
                     [](char ch) { return ch >= 'a' && ch <= 'z'; });
}

bool NoFusedCommands(const std::vector<std::string>& toks) {
  for (const auto& t : toks) {
    if (t.find('$', 1) != std::string::npos) return false;
  }
  return true;
}

std::set<std::string> KeywordCommands(const std::vector<std::string>& toks) {
  std::set<std::string> kws;
  for (const auto& t : toks) {
    if (IsKeyword(t) && t != "$end") kws.insert(t);
  }
  return kws;
}

const std::set<std::string>& FourStateKeywords() {
  static const std::set<std::string> kKeywords = {
      "$comment",  "$date",           "$dumpall", "$dumpoff",   "$dumpon",
      "$dumpvars", "$enddefinitions", "$scope",   "$timescale", "$upscope",
      "$var",      "$version"};
  return kKeywords;
}

const std::set<std::string>& ExtendedCheckpointAndDeclarationKeywords() {
  static const std::set<std::string> kKeywords = {
      "$comment",        "$date",         "$dumpports",
      "$dumpportsall",   "$dumpportsoff", "$dumpportson",
      "$enddefinitions", "$scope",        "$timescale",
      "$upscope",        "$var",          "$version"};
  return kKeywords;
}

std::set<std::string> KeywordsOutside(const std::string& content,
                                      const std::set<std::string>& known) {
  std::set<std::string> extra;
  for (const auto& kw : KeywordCommands(Tokens(content))) {
    if (known.count(kw) == 0) extra.insert(kw);
  }
  return extra;
}

std::set<std::string> ExtraKeywords(const std::string& content) {
  return KeywordsOutside(content, ExtendedCheckpointAndDeclarationKeywords());
}

size_t UnclosedSections(const std::vector<std::string>& toks) {
  size_t openers = 0;
  size_t ends = 0;
  for (const auto& t : toks) {
    if (!IsKeyword(t)) continue;
    (t == "$end" ? ends : openers)++;
  }
  return openers - ends;
}

struct SectionScan {
  std::vector<std::string> body;
  bool closed = false;
};
SectionScan ScanSection(const std::vector<std::string>& toks,
                        std::string_view keyword) {
  SectionScan scan;
  size_t i = 0;
  while (i < toks.size() && toks[i] != keyword) ++i;
  for (++i; i < toks.size(); ++i) {
    if (IsKeyword(toks[i])) {
      scan.closed = (toks[i] == "$end");
      return scan;
    }
    scan.body.push_back(toks[i]);
  }
  return scan;
}

class ExtendedVcdKeywordCommands : public ExtendedVcdFromSource {
 protected:
  static std::string Design(const std::string& t_items,
                            const std::string& stimulus) {
    return "module dut(input a, output b);\n"
           "  assign b = a;\n"
           "endmodule\n"
           "module t;\n"
           "  logic a = 1'b0;\n"
           "  wire b;\n"
           "  dut u(a, b);\n" +
           t_items + "  initial begin\n" + stimulus +
           "  end\n"
           "endmodule\n";
  }

  std::string RunSrc(const std::string& src, bool close_file = true) {
    RunSource(src, close_file);
    return DumpFile("dump2.dump");
  }

  std::string RunVcd(const std::string& t_items, const std::string& stimulus,
                     bool close_file = true) {
    return RunSrc(Design(t_items, stimulus), close_file);
  }
};

const char kCallThenChange[] =
    "    $dumpports(u, \"dump2.dump\");\n"
    "    #10 a = 1'b1;\n";

TEST_F(ExtendedVcdKeywordCommands, GeneralInfoSectionsAreKeywordBounded) {
  auto content = RunSrc(
      "module dut(input a);\n"
      "  timeunit 1ns;\n"
      "  timeprecision 1fs;\n"
      "endmodule\n"
      "module t;\n"
      "  timeunit 1ns;\n"
      "  timeprecision 1fs;\n"
      "  logic a = 1'b0;\n"
      "  dut u(a);\n"
      "  initial begin\n"
      "    $dumpports(u, \"dump2.dump\");\n"
      "    #1 a = 1'b1;\n"
      "  end\n"
      "endmodule\n",
      false);
  auto toks = Tokens(content);
  struct Section {
    const char* keyword;
    const char* info;
  } sections[] = {
      {"$date", nullptr}, {"$version", "DeltaHDL"}, {"$timescale", "1fs"}};
  for (const auto& s : sections) {
    auto scan = ScanSection(toks, s.keyword);
    EXPECT_TRUE(scan.closed) << s.keyword << " section not closed by $end\n"
                             << content;
    ASSERT_FALSE(scan.body.empty()) << s.keyword << " section is empty\n"
                                    << content;
    if (s.info != nullptr) {
      EXPECT_NE(std::find(scan.body.begin(), scan.body.end(), s.info),
                scan.body.end())
          << s.info << " escapes its section\n"
          << content;
    }
  }
}

TEST_F(ExtendedVcdKeywordCommands,
       ProductionDumperInsertsInfoAsKeywordSection) {
  auto content = RunVcd("",
                        "    $dumpports(u, \"dump2.dump\");\n"
                        "    $dumpportslimit(400);\n"
                        "    repeat (40) #1 a = ~a;\n");
  auto p_defs_end = content.find("$enddefinitions");
  ASSERT_NE(p_defs_end, std::string::npos) << content;
  auto p_comment = content.find("$comment", p_defs_end);
  ASSERT_NE(p_comment, std::string::npos) << content;
  auto toks = Tokens(content);
  auto scan = ScanSection(toks, "$comment");
  EXPECT_TRUE(scan.closed) << content;
  bool notice_inside = false;
  for (const auto& w : scan.body) {
    if (w.find("reached") != std::string::npos) notice_inside = true;
  }
  EXPECT_TRUE(notice_inside) << content;
  EXPECT_TRUE(NoFusedCommands(toks)) << content;
}

TEST_F(ExtendedVcdKeywordCommands, OpenExtendedFileUsesNoAdditionalKeyword) {
  auto content = RunVcd("", kCallThenChange, false);
  ASSERT_NE(content.find("$enddefinitions"), std::string::npos) << content;
  ASSERT_NE(content.find("\n#10\n"), std::string::npos) << content;
  EXPECT_EQ(ExtraKeywords(content), std::set<std::string>{}) << content;
}

TEST_F(ExtendedVcdKeywordCommands, FourStateFileGainsNoAdditionalKeyword) {
  RunSource(Design("",
                   "    $dumpfile(\"dump1.dump\");\n"
                   "    $dumpvars;\n"
                   "    #10 a = 1'b1;\n"));
  auto content = DumpFile("dump1.dump");
  ASSERT_NE(content.find("\n#10\n"), std::string::npos) << content;
  EXPECT_EQ(KeywordsOutside(content, FourStateKeywords()),
            std::set<std::string>{})
      << content;
}

TEST_F(ExtendedVcdKeywordCommands, TaskReachedFromAlwaysStillOneAddition) {
  auto content = RunVcd(
      "  logic go = 1'b0;\n"
      "  always @(posedge go) $dumpports(u, \"dump2.dump\");\n",
      "    #5 go = 1'b1;\n"
      "    #10 a = 1'b1;\n");
  ASSERT_NE(content.find("\n#15\n"), std::string::npos) << content;
  EXPECT_EQ(ExtraKeywords(content), std::set<std::string>{"$vcdclose"})
      << content;
  EXPECT_TRUE(NoFusedCommands(Tokens(content))) << content;
}

TEST_F(ExtendedVcdKeywordCommands, PortCheckpointSectionsAreNotAdditions) {
  auto content = RunVcd("",
                        "    $dumpports(u, \"dump2.dump\");\n"
                        "    #10 a = 1'b1;\n"
                        "    #10 $dumpportsall;\n"
                        "    #10 $dumpportsoff;\n"
                        "    #10 $dumpportson;\n"
                        "    #10 a = 1'b0;\n");
  auto toks = Tokens(content);
  EXPECT_EQ(CountToken(toks, "$dumpportsall"), 1u) << content;
  EXPECT_EQ(CountToken(toks, "$dumpportsoff"), 1u) << content;
  EXPECT_EQ(CountToken(toks, "$dumpportson"), 1u) << content;
  EXPECT_EQ(ExtraKeywords(content), std::set<std::string>{"$vcdclose"})
      << content;
  EXPECT_EQ(UnclosedSections(toks), 0u) << content;
}

TEST_F(ExtendedVcdKeywordCommands, TaskBodyDumpportsStillOneAddition) {
  auto content = RunVcd(
      "  task start_dump;\n"
      "    $dumpports(u, \"dump2.dump\");\n"
      "  endtask\n",
      "    start_dump;\n"
      "    #10 a = 1'b1;\n");
  ASSERT_NE(content.find("\n#10\n"), std::string::npos) << content;
  EXPECT_EQ(ExtraKeywords(content), std::set<std::string>{"$vcdclose"})
      << content;
}

TEST_F(ExtendedVcdKeywordCommands, SectionSeriesUnbrokenByAllValueForms) {
  auto content = RunSrc(
      "module dut(input s, input [7:0] v);\n"
      "endmodule\n"
      "module t;\n"
      "  logic s = 1'b0;\n"
      "  logic [7:0] v = 8'b00000000;\n"
      "  dut u(s, v);\n"
      "  initial begin\n"
      "    $dumpports(u, \"dump2.dump\");\n"
      "    #10 v = 8'b10xz01zx;\n"
      "    #10 s = 1'bx;\n"
      "    #10 s = 1'bz;\n"
      "  end\n"
      "endmodule\n");
  auto toks = Tokens(content);
  EXPECT_EQ(StatesFor(After(content, "#10"), PortCode(content, "u", "v")),
            "UDNZDUZN")
      << content;
  EXPECT_EQ(StatesFor(After(content, "#20"), PortCode(content, "u", "s")), "NZ")
      << content;
  EXPECT_TRUE(NoFusedCommands(toks)) << content;
  EXPECT_EQ(UnclosedSections(toks), 0u) << content;
  EXPECT_EQ(ExtraKeywords(content), std::set<std::string>{"$vcdclose"})
      << content;
}

}  // namespace
}  // namespace delta
