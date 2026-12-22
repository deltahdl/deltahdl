#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <set>
#include <string>
#include <vector>

#include "fixture_memory_vcd.h"
#include "helpers_text_lines.h"
#include "model_vcd_token_grammar.h"
#include "simulator/evaluation.h"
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

TEST(VcdValueChanges, AScalarIsWrittenAsOneOfTheFourValues) {
  MemoryVcd dump;
  for (const char* digit : {"0", "1", "x", "z"}) {
    dump.vcd.RegisterSignal(VcdSignalSpec{"s", 1, dump.Holding(digit)});
  }
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpAll(); }),
            "$dumpall\n0!\n1\"\nx#\nz$\n$end\n");
}

TEST(VcdValueChanges, ARealIsWrittenWithSixteenSignificantDigits) {
  MemoryVcd dump;
  Variable* third = dump.Holding("0");
  third->value = MakeRealVec(dump.arena, 1.0 / 3.0, 64);
  VcdSignalSpec spec{"r", 64, third};
  spec.data_type = VcdDataType::kReal;
  dump.vcd.RegisterSignal(spec);
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpAll(); }),
            "$dumpall\nr0.3333333333333333 !\n$end\n");
}

}  // namespace
