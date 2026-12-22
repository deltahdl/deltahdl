#include <gtest/gtest.h>

#include <cstdint>
#include <string_view>
#include <vector>

#include "fixture_memory_vcd.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

struct ShortenedValue {
  std::string_view held;
  const char* record;
};

TEST(VcdValueFormats, AVectorDropsTheDigitsThatLeftExtensionGivesBack) {
  const std::vector<ShortenedValue> kValues = {
      {"0010", "b10 !\n"},   {"xx10", "bx10 !\n"},  {"zzx0", "bzx0 !\n"},
      {"0x10", "b0x10 !\n"}, {"1111", "b1111 !\n"}, {"0000", "b0 !\n"},
      {"xxxx", "bx !\n"},    {"zzzz", "bz !\n"},
  };
  for (const ShortenedValue& value : kValues) {
    MemoryVcd dump;
    dump.vcd.RegisterSignal(VcdSignalSpec{"v", 4, dump.Holding(value.held)});
    EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpChangedValues(0); }),
              value.record)
        << value.held;
  }
}

TEST(VcdValueFormats, AnEventIsMarkedOnlyInTheTimeStepThatTriggeredIt) {
  MemoryVcd dump;
  Variable* event = dump.Holding("0");
  event->is_event = true;
  event->triggered_ticks = 5;
  VcdSignalSpec spec{"e", 1, event};
  spec.data_type = VcdDataType::kEvent;
  dump.vcd.RegisterSignal(spec);
  const auto kStep = [&dump](uint64_t time) {
    return dump.Added([time](VcdWriter& w) {
      w.WriteTimestamp(time);
      w.DumpChangedValues(0);
    });
  };
  EXPECT_EQ(kStep(4), "#4\n");
  EXPECT_EQ(kStep(5), "#5\n1!\n");
  EXPECT_EQ(kStep(6), "#6\n");
}

}  // namespace
