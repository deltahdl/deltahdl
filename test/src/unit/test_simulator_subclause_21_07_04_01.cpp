#include <gtest/gtest.h>

#include "fixture_memory_vcd.h"
#include "helpers_text_section.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

TEST(ExtendedVcdVersion, TheVersionListsADumpportsCallMadeBeforeItIsWritten) {
  MemoryVcd dump;
  dump.vcd.BufferDeclarations();
  dump.vcd.WriteHeader("1ns");
  dump.vcd.AddVersionCommand("$dumpports(t.u1, \"p.vcd\")");
  dump.vcd.Flush();
  EXPECT_EQ(TextBetween(dump.text.str(), "$version\n", "$end\n"),
            "  DeltaHDL 0.1.0\n"
            "  $dumpports(t.u1, \"p.vcd\")\n");
  EXPECT_EQ(dump.Added([](VcdWriter& w) {
    w.AddVersionCommand("$dumpports(t.u2, \"q.vcd\")");
    w.Flush();
  }),
            "");
}

}  // namespace
