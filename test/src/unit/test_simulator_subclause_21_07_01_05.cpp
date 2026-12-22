#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_memory_vcd.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

constexpr std::string_view kDeclaration = "$var wire 1 ! v $end\n";
constexpr std::string_view kCheckpoint = "$dumpall\n1!\n$end\n";

std::string LimitReached(uint64_t limit) {
  return "$comment\n  Dump limit of " + std::to_string(limit) +
         " bytes reached, dumping stopped.\n$end\n";
}

TEST(VcdSizeLimit, DumpingStopsWithACommentOnceTheFileHoldsTheLimit) {
  const uint64_t kLimit = kDeclaration.size() + kCheckpoint.size();
  const auto kDumpAll = [](VcdWriter& w) { w.DumpAll(); };
  MemoryVcd dump;
  Variable* value = dump.Holding("1");
  dump.vcd.RegisterSignal(VcdSignalSpec{"v", 1, value});
  dump.vcd.SetSizeLimit(kLimit);
  EXPECT_EQ(dump.Added(kDumpAll), kCheckpoint);
  EXPECT_EQ(dump.Added(kDumpAll), LimitReached(kLimit));
  value->value = dump.Bits("0");
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpChangedValues(0); }), "");
  for (const VcdStep& step : kDumpingSteps) {
    EXPECT_EQ(dump.Added(step.write), "") << step.name;
  }
}

TEST(VcdSizeLimit, DeclarationsStillHeldBackCountTowardsTheLimit) {
  const auto kFile = [](uint64_t limit) {
    MemoryVcd dump;
    dump.vcd.BufferDeclarations();
    dump.vcd.RegisterSignal(VcdSignalSpec{"v", 1, dump.Holding("1")});
    dump.vcd.SetSizeLimit(limit);
    dump.vcd.DumpAll();
    dump.vcd.Flush();
    return dump.text.str();
  };
  const uint64_t kHeld = kDeclaration.size();
  EXPECT_EQ(kFile(kHeld), std::string(kDeclaration) + LimitReached(kHeld));
  EXPECT_EQ(kFile(kHeld + kCheckpoint.size()),
            std::string(kDeclaration) + std::string(kCheckpoint));
}

}  // namespace
