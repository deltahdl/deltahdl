#include <gtest/gtest.h>

#include <ctime>
#include <iomanip>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "fixture_memory_vcd.h"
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
  std::istringstream date(
      TextBetween(dump.text.str(), "$date\n  ", "\n$end\n"));
  std::tm written{};
  date >> std::get_time(&written, "%b %d, %Y %H:%M:%S");
  ASSERT_FALSE(date.fail());
  written.tm_isdst = -1;
  const std::time_t kWritten = std::mktime(&written);
  EXPECT_GE(kWritten, kBefore);
  EXPECT_LE(kWritten, kAfter);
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

}  // namespace
