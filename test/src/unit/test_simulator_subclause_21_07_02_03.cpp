#include <gtest/gtest.h>

#include "fixture_memory_vcd.h"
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

}  // namespace
