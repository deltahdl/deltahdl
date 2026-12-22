#include <gtest/gtest.h>

#include "fixture_memory_vcd.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

TEST(ExtendedVcdNodes, APortIsDeclaredByItsIndexOrAsOneBit) {
  MemoryVcd dump;
  dump.vcd.SetExtendedPortNodes();
  dump.vcd.RegisterSignal(VcdSignalSpec{"carry", 1, dump.Holding("0")});
  VcdSignalSpec bus{"data", 4, dump.Holding("0000")};
  bus.msb = 0;
  bus.lsb = 3;
  dump.vcd.RegisterSignal(bus);
  EXPECT_EQ(dump.text.str(),
            "$var port 1 <0 carry $end\n"
            "$var port [0:3] <1 data $end\n");
}

}  // namespace
