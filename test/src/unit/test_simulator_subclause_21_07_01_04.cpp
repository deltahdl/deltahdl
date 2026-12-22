#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_memory_vcd.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

std::string Changes(MemoryVcd& dump) {
  return dump.Added([](VcdWriter& w) { w.DumpChangedValues(0); });
}

TEST(VcdCheckpoint, ACheckpointShowsTheSelectedVariablesAlone) {
  MemoryVcd dump;
  dump.vcd.RegisterSignal(VcdSignalSpec{"unlisted", 1, dump.Holding("1")});
  dump.vcd.RegisterSignal(VcdSignalSpec{"listed", 1, dump.Holding("1")});
  dump.vcd.DumpScopeSelectedValues({"listed"}, 1);
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpAll(); }),
            "$dumpall\n1\"\n$end\n");
}

TEST(VcdCheckpoint, OnlyTheVariablesThatChangedAreRecorded) {
  MemoryVcd dump;
  Variable* steady = dump.Holding("0");
  Variable* moving = dump.Holding("0");
  dump.vcd.RegisterSignal(VcdSignalSpec{"steady", 1, steady});
  dump.vcd.RegisterSignal(VcdSignalSpec{"moving", 1, moving});
  EXPECT_EQ(Changes(dump), "0!\n0\"\n");
  EXPECT_EQ(Changes(dump), "");
  moving->value = dump.Bits("1");
  EXPECT_EQ(Changes(dump), "1\"\n");
  moving->value = dump.Bits("x");
  EXPECT_EQ(Changes(dump), "x\"\n");
  EXPECT_EQ(Changes(dump), "");
}

TEST(VcdCheckpoint, AnUnlistedVariableThatChangedIsNotRecorded) {
  MemoryVcd dump;
  Variable* unlisted = dump.Holding("0");
  Variable* listed = dump.Holding("0");
  dump.vcd.RegisterSignal(VcdSignalSpec{"unlisted", 1, unlisted});
  dump.vcd.RegisterSignal(VcdSignalSpec{"listed", 1, listed});
  dump.vcd.DumpScopeSelectedValues({"listed"}, 1);
  unlisted->value = dump.Bits("1");
  listed->value = dump.Bits("1");
  EXPECT_EQ(Changes(dump), "1\"\n");
}

TEST(VcdCheckpoint, AMemberOfAStructureIsRecordedOnlyWhenItChanged) {
  MemoryVcd dump;
  Variable* whole = dump.Holding("10100011");
  const auto kMember = [&dump, whole](std::string_view name,
                                      uint32_t bit_offset) {
    VcdSignalSpec spec{name, 4, whole};
    spec.bit_offset = bit_offset;
    spec.is_field = true;
    dump.vcd.RegisterSignal(spec);
  };
  kMember("high", 4);
  kMember("low", 0);
  EXPECT_EQ(Changes(dump), "b1010 !\nb11 \"\n");
  whole->value = dump.Bits("10101011");
  EXPECT_EQ(Changes(dump), "b1011 \"\n");
  EXPECT_EQ(Changes(dump), "");
}

TEST(VcdCheckpoint, ATimeIsWrittenOnceForAllItsRecords) {
  MemoryVcd dump;
  dump.vcd.RegisterSignal(VcdSignalSpec{"v", 1, dump.Holding("1")});
  const auto kTime = [](VcdWriter& w) { w.WriteTimestamp(5); };
  EXPECT_EQ(dump.Added(kTime), "#5\n");
  EXPECT_EQ(dump.Added(kTime), "");
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpAll(5); }),
            "$dumpall\n1!\n$end\n");
}

}  // namespace
