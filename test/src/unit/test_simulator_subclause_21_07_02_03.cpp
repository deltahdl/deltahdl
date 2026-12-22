#include <gtest/gtest.h>

#include <ctime>
#include <string>
#include <utility>
#include <vector>

#include "fixture_memory_dump_run.h"
#include "fixture_memory_vcd.h"
#include "helpers_text_lines.h"
#include "helpers_text_section.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

TEST(VcdKeywordCommands, AVariableInAScopeIsDeclaredByItsOwnName) {
  MemoryVcd dump;
  VcdSignalSpec inner;
  inner.name = "u.v";
  inner.var = dump.Holding("0");
  inner.ref_name = "v";
  EXPECT_EQ(dump.Added([&inner](VcdWriter& w) { w.RegisterSignal(inner); }),
            "$var wire 1 ! v $end\n");
}

TEST(VcdKeywordCommands, TheHeaderGivesTheTimeTheFileWasGenerated) {
  MemoryVcd dump;
  const std::time_t kBefore = std::time(nullptr);
  dump.vcd.WriteHeader("1ns");
  const std::time_t kAfter = std::time(nullptr);
  EXPECT_GE(dump.time_asked, kBefore);
  EXPECT_LE(dump.time_asked, kAfter);
  EXPECT_EQ(TextBetween(dump.text.str(), "$date\n  ", "\n$end\n"),
            "Mar 09, 2004 17:46:28");
}

TEST(VcdKeywordCommands, TheVersionNamesTheDumpfileCallThatWasMade) {
  MemoryVcd named;
  named.vcd.WriteHeader("10ps", "\"dump1.dump\"");
  EXPECT_EQ(TextFrom(named.text.str(), "$version"),
            "$version\n  DeltaHDL 0.1.0\n  $dumpfile(\"dump1.dump\")\n$end\n"
            "$timescale\n  10ps\n$end\n");
  MemoryVcd unnamed;
  unnamed.vcd.WriteHeader("10ps");
  EXPECT_EQ(TextFrom(unnamed.text.str(), "$version"),
            "$version\n  DeltaHDL 0.1.0\n$end\n"
            "$timescale\n  10ps\n$end\n");
}

TEST(VcdKeywordCommands, AScopeNamesItsKindAndEndsWithUpscope) {
  const std::vector<std::pair<VcdScopeKind, std::string>> kKinds = {
      {VcdScopeKind::kModule, "module"},     {VcdScopeKind::kTask, "task"},
      {VcdScopeKind::kFunction, "function"}, {VcdScopeKind::kBegin, "begin"},
      {VcdScopeKind::kFork, "fork"},
  };
  for (const auto& [kKind, kKeyword] : kKinds) {
    MemoryVcd dump;
    dump.vcd.BeginScope("s", kKind);
    dump.vcd.EndScope();
    EXPECT_EQ(dump.text.str(),
              "$scope " + kKeyword + " s $end\n$upscope $end\n");
  }
}

TEST(VcdKeywordCommands, EveryInstanceOpensItsScopeOnce) {
  MemoryDumpRun run;
  run.Run(
      "module leaf(input i, output wire [3:0] o);\n"
      "  logic v = 1'b1;\n"
      "  assign o = {4{i}};\n"
      "endmodule\n"
      "module mid(input i);\n"
      "  wire [3:0] w;\n"
      "  leaf s(i, w);\n"
      "endmodule\n"
      "module t;\n"
      "  logic a = 1'b0;\n"
      "  wire [3:0] q;\n"
      "  mid m(a);\n"
      "  leaf n(a, q);\n"
      "  initial $dumpvars;\n"
      "endmodule\n");
  EXPECT_EQ(DumpOutline(run.OnlyFile()),
            "module t{ a module m{ i module s{ i o v } w } "
            "module n{ i o v } q } ");
}

TEST(VcdKeywordCommands, ABlockAndATaskOpenScopesOfTheirOwnKind) {
  MemoryDumpRun run;
  run.Run(
      "module t;\n"
      "  task tk; int tv; tv = 7; endtask\n"
      "  initial begin : b1\n"
      "    int bv;\n"
      "    bv = 1;\n"
      "    fork : f1\n"
      "      int fv;\n"
      "      fv = 2;\n"
      "    join\n"
      "    tk();\n"
      "    #2;\n"
      "  end\n"
      "  initial #1 $dumpvars;\n"
      "endmodule\n");
  const std::string kOutline = DumpOutline(run.OnlyFile());
  EXPECT_TRUE(Holds(kOutline, "begin b1{ bv fork f1{ fv } } ")) << kOutline;
  EXPECT_TRUE(Holds(kOutline, "task tk{ tv } ")) << kOutline;
}

TEST(VcdKeywordCommands, ADumpWithNoTopLevelModuleOpensNoScope) {
  MemoryDumpRun run;
  run.f.ctx.Vcd().SetDumpFileName("none.vcd");
  ASSERT_NE(run.f.ctx.OpenVcdDump("", false, VcdFileType::kFourState), nullptr);
  run.f.ctx.CloseVcdDump();
  EXPECT_FALSE(Holds(run.OnlyFile(), "scope")) << run.OnlyFile();
}

TEST(VcdKeywordCommands, APackageIsAScopeOfItsOwn) {
  MemoryDumpRun run;
  run.Run(
      "package p;\n"
      "  int v = 3;\n"
      "endpackage\n"
      "module t;\n"
      "  int w = 1;\n"
      "  initial $dumpvars;\n"
      "endmodule\n");
  EXPECT_EQ(DumpOutline(run.OnlyFile()), "module t{ w } module p{ v } ");
}

}  // namespace
