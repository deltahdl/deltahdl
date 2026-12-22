#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <set>
#include <string>
#include <vector>

#include "fixture_memory_vcd.h"
#include "helpers_text_lines.h"
#include "model_vcd_token_grammar.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

constexpr size_t kOneCharacterCodes = 94;

TEST(VcdIdentifierCodes, EveryVariableHasAPrintableCodeOfItsOwn) {
  constexpr size_t kFirstOfThreeCharacters =
      kOneCharacterCodes + kOneCharacterCodes * kOneCharacterCodes;
  MemoryVcd dump;
  Variable* low = dump.Holding("0");
  for (size_t i = 0; i <= kFirstOfThreeCharacters; ++i) {
    dump.vcd.RegisterSignal(VcdSignalSpec{"s", 1, low});
  }
  const std::vector<std::string> kCodes =
      CollectVarCodes(Tokens(dump.text.str()));
  ASSERT_EQ(kCodes.size(), kFirstOfThreeCharacters + 1);
  EXPECT_EQ(std::set<std::string>(kCodes.begin(), kCodes.end()).size(),
            kCodes.size());
  EXPECT_TRUE(std::ranges::all_of(kCodes, IsPrintableAscii));
  EXPECT_EQ(kCodes[kOneCharacterCodes - 1], "~");
  EXPECT_EQ(kCodes[kOneCharacterCodes], "!!");
  EXPECT_EQ(kCodes[kFirstOfThreeCharacters], "!!!");
}

TEST(VcdIdentifierCodes, AValueChangeNamesOnlyItsOwnVariable) {
  MemoryVcd dump;
  Variable* low = dump.Holding("0");
  for (size_t i = 0; i < kOneCharacterCodes; ++i) {
    dump.vcd.RegisterSignal(VcdSignalSpec{"s", 1, low});
  }
  dump.vcd.RegisterSignal(VcdSignalSpec{"last", 1, dump.Holding("1")});
  const std::vector<std::string> kRecords =
      Lines(dump.Added([](VcdWriter& w) { w.DumpAll(); }));
  EXPECT_EQ(CountLine(kRecords, "0!"), 1U);
  EXPECT_EQ(CountLine(kRecords, "1!"), 0U);
  EXPECT_EQ(CountLine(kRecords, "1!!"), 1U);
}

TEST(VcdIdentifierCodes, AnElementOfAMemoryTakesNoCode) {
  MemoryVcd dump;
  Variable* low = dump.Holding("0");
  EXPECT_EQ(dump.Added([low](VcdWriter& w) {
    w.RegisterSignal(VcdSignalSpec{"mem[3]", 1, low});
  }),
            "");
  EXPECT_EQ(dump.Added([low](VcdWriter& w) {
    w.RegisterSignal(VcdSignalSpec{"v", 1, low});
  }),
            "$var wire 1 ! v $end\n");
}

}  // namespace
