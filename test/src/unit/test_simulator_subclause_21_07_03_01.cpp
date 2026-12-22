#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "fixture_memory_vcd.h"
#include "helpers_text_lines.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

struct ScheduledPortsVcd : MemoryVcd {
  std::vector<Variable*> held;

  explicit ScheduledPortsVcd(const std::vector<std::string_view>& ports) {
    vcd.SetExtended();
    vcd.SetExtendedPortNodes();
    vcd.SetTopScope("t");
    for (std::string_view port : ports) {
      held.push_back(Holding("0"));
      vcd.RegisterSignal(VcdSignalSpec{port, 1, held.back()});
    }
  }

  std::string RecordedPorts() {
    std::string codes;
    for (const std::string& record :
         Lines(Added([](VcdWriter& w) { w.DumpChangedValues(0); }))) {
      if (record[0] == 'p') codes += record.substr(record.find('<'));
    }
    return codes;
  }

  std::string PortsAfterAChange() {
    for (Variable* port : held) port->value = Bits("1");
    return RecordedPorts();
  }
};

TEST(VcdPortSelection, OnlyAPortDumpIsAnExtendedFile) {
  EXPECT_FALSE(MemoryVcd().vcd.IsExtended());
  EXPECT_TRUE(ScheduledPortsVcd({}).vcd.IsExtended());
}

TEST(VcdPortSelection, ACallWithNoScopeDumpsThePortsOfItsOwnModule) {
  ScheduledPortsVcd dump({"p"});
  dump.vcd.SchedulePortDumpStart({}, 3);
  EXPECT_EQ(dump.RecordedPorts(), "<0");
  EXPECT_EQ(dump.PortsAfterAChange(), "<0");
}

TEST(VcdPortSelection, EachCallAddsThePortsOfItsScopesAndNoneBelowThem) {
  ScheduledPortsVcd dump({"p", "u1.a", "u1.s.b", "u2.c"});
  dump.vcd.SchedulePortDumpStart({"t.u1"}, 3);
  dump.vcd.SchedulePortDumpStart({"t.u2"}, 3);
  EXPECT_EQ(dump.RecordedPorts(), "<1<3");
  EXPECT_EQ(dump.PortsAfterAChange(), "<1<3");
}

TEST(VcdPortSelection, ACallWithNoScopeKeepsThePortsAnotherCallNames) {
  ScheduledPortsVcd named_first({"p", "u1.a"});
  named_first.vcd.SchedulePortDumpStart({"t.u1"}, 3);
  named_first.vcd.SchedulePortDumpStart({}, 3);
  EXPECT_EQ(named_first.RecordedPorts(), "<0<1");
  EXPECT_EQ(named_first.PortsAfterAChange(), "<0<1");
  ScheduledPortsVcd named_last({"p", "u1.a"});
  named_last.vcd.SchedulePortDumpStart({}, 3);
  named_last.vcd.SchedulePortDumpStart({"t.u1"}, 3);
  EXPECT_EQ(named_last.RecordedPorts(), "<0<1");
  EXPECT_EQ(named_last.PortsAfterAChange(), "<0<1");
}

}  // namespace
