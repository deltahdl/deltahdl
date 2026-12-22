#include <gtest/gtest.h>

#include "fixture_memory_dump_run.h"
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

TEST(VcdSuspension, ARunIsRecordedOnlyWhileItsDumpIsOn) {
  MemoryDumpRun run;
  run.Run(
      "module t;\n"
      "  logic a = 1'b0;\n"
      "  initial begin\n"
      "    $dumpvars;\n"
      "    #1 $dumpoff;\n"
      "    #1 a = 1'b1;\n"
      "    #1 $dumpon;\n"
      "    #1 $dumpall;\n"
      "    #1 $dumpflush;\n"
      "    a = 1'b0;\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(DumpedValues(run.OnlyFile()),
            "#0\n$dumpvars\n0!\n$end\n"
            "#1\n$dumpoff\nx!\n$end\n"
            "#3\n$dumpon\n1!\n$end\n"
            "#4\n$dumpall\n1!\n$end\n"
            "#5\n0!\n"
            "#6\n");
}

TEST(VcdSuspension, ATaskThatControlsNoOpenDumpOpensNone) {
  MemoryDumpRun run;
  run.Run(
      "module t;\n"
      "  initial begin\n"
      "    $dumpoff;\n"
      "    $dumpon;\n"
      "    $dumpall;\n"
      "    $dumpflush;\n"
      "    $dumplimit(9);\n"
      "    $dumpportsoff;\n"
      "    $dumpportson;\n"
      "    $dumpportsall;\n"
      "    $dumpportsflush;\n"
      "    $dumpportslimit(9);\n"
      "    $vcdclose;\n"
      "    #1;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(run.Names(), "");
}

}  // namespace
