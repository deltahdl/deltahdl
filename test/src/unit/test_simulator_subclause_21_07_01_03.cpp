#include <gtest/gtest.h>

#include "fixture_memory_vcd.h"
#include "simulator/evaluation.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

TEST(VcdSuspension, ACheckpointOfEverySelectedVariableStopsAndResumesTheDump) {
  MemoryVcd dump;
  Variable* scalar = dump.Holding("1");
  Variable* vector = dump.Holding("1111");
  Variable* real = dump.Holding("0");
  real->value = MakeRealVec(dump.arena, 2.5, 64);
  Variable* event = dump.Holding("0");
  event->is_event = true;
  dump.vcd.RegisterSignal(VcdSignalSpec{"unlisted", 1, dump.Holding("1")});
  dump.vcd.RegisterSignal(VcdSignalSpec{"scalar", 1, scalar});
  dump.vcd.RegisterSignal(VcdSignalSpec{"vector", 4, vector});
  VcdSignalSpec real_spec{"real", 64, real};
  real_spec.data_type = VcdDataType::kReal;
  dump.vcd.RegisterSignal(real_spec);
  VcdSignalSpec event_spec{"event", 1, event};
  event_spec.data_type = VcdDataType::kEvent;
  dump.vcd.RegisterSignal(event_spec);
  dump.vcd.DumpScopeSelectedValues({"scalar", "vector", "real", "event"}, 1);

  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpOff(); }),
            "$dumpoff\nx\"\nbx #\nr0 $\n$end\n");
  EXPECT_FALSE(dump.vcd.IsEnabled());

  scalar->value = dump.Bits("0");
  vector->value = dump.Bits("0010");
  real->value = MakeRealVec(dump.arena, 1.5, 64);
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpChangedValues(0); }), "");

  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpOn(); }),
            "$dumpon\n0\"\nb10 #\nr1.5 $\n$end\n");
  EXPECT_TRUE(dump.vcd.IsEnabled());
}

TEST(VcdSuspension, EachCheckpointFollowsTheTimeItsTaskRuns) {
  MemoryVcd dump;
  Variable* scalar = dump.Holding("1");
  dump.vcd.RegisterSignal(VcdSignalSpec{"scalar", 1, scalar});
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpAllValues(10); }),
            "#10\n$dumpvars\n1!\n$end\n");
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpOff(210); }),
            "#210\n$dumpoff\nx!\n$end\n");
  scalar->value = dump.Bits("0");
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpOn(1010); }),
            "#1010\n$dumpon\n0!\n$end\n");
  EXPECT_EQ(dump.Added([](VcdWriter& w) { w.DumpOff(1910); }),
            "#1910\n$dumpoff\nx!\n$end\n");
}

}  // namespace
