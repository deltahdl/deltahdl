#include <gtest/gtest.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <functional>
#include <memory>
#include <ostream>
#include <sstream>
#include <streambuf>
#include <string>
#include <utility>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "common/types.h"
#include "fixture_diagnosed.h"
#include "helpers_reported_error.h"
#include "parser/ast_type.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

struct MemoryVcd {
  std::stringbuf text;
  VcdWriter vcd{std::make_unique<std::ostream>(&text)};

  std::string Added(const std::function<void(VcdWriter&)>& write) {
    const std::size_t kBefore = text.str().size();
    write(vcd);
    return text.str().substr(kBefore);
  }
};

struct VcdStep {
  const char* name;
  void (*write)(VcdWriter&);
  const char* text;
};

constexpr std::array<VcdStep, 7> kDumpingSteps = {{
    {"every value", [](VcdWriter& vcd) { vcd.DumpAllValues(); },
     "$dumpvars\n$end\n"},
    {"every value at a time", [](VcdWriter& vcd) { vcd.DumpAllValues(5); },
     "#5\n$dumpvars\n$end\n"},
    {"the values of a scope",
     [](VcdWriter& vcd) { vcd.DumpScopeSelectedValues({"top"}, 0); },
     "$dumpvars\n$end\n"},
    {"the values of a scope at a time",
     [](VcdWriter& vcd) { vcd.DumpScopeSelectedValues({"top"}, 0, 6); },
     "#6\n$dumpvars\n$end\n"},
    {"a checkpoint", [](VcdWriter& vcd) { vcd.DumpAll(); }, "$dumpall\n$end\n"},
    {"a checkpoint at a time", [](VcdWriter& vcd) { vcd.DumpAll(7); },
     "#7\n$dumpall\n$end\n"},
    {"a time", [](VcdWriter& vcd) { vcd.WriteTimestamp(8); }, "#8\n"},
}};

TEST(VcdWriterInMemory, EachDumpingStepWritesItsText) {
  MemoryVcd m;
  for (const VcdStep& step : kDumpingSteps) {
    EXPECT_EQ(m.Added(step.write), step.text) << step.name;
  }
}

TEST(VcdWriterInMemory, NoDumpingStepWritesOnceDumpingIsOff) {
  MemoryVcd m;
  m.vcd.DumpOff();
  for (const VcdStep& step : kDumpingSteps) {
    EXPECT_EQ(m.Added(step.write), "") << step.name;
  }
}

TEST(VcdWriterInMemory, ChangesAreWrittenOnlyWhileDumpingIsOnAndStarted) {
  MemoryVcd m;
  Arena arena;
  Variable var;
  const auto kChange = [&](uint64_t bit) {
    return m.Added([&](VcdWriter& vcd) {
      var.value = MakeLogic4VecVal(arena, 1, bit);
      vcd.WriteTimestamp(bit + 1);
      vcd.DumpChangedValues(0);
    });
  };
  m.vcd.RegisterSignal(VcdSignalSpec{"clk", 1, &var});
  m.vcd.ArmDumpvarsStart();
  EXPECT_EQ(kChange(0), "");
  m.vcd.DumpAllValues();
  EXPECT_EQ(kChange(1), "#2\n1!\n");
  m.vcd.DumpOff();
  EXPECT_EQ(kChange(0), "");
}

TEST(VcdWriterInMemory, TheDefinitionsEndWithTheirCommand) {
  MemoryVcd m;
  EXPECT_EQ(m.Added([](VcdWriter& vcd) { vcd.EndDefinitions(); }),
            "$enddefinitions $end\n");
}

struct PortDump : MemoryVcd {
  PortDump() {
    vcd.SetExtended();
    vcd.SetExtendedPortNodes();
    vcd.SchedulePortDumpStart({"top"}, 3);
  }

  std::string Started() {
    return Added([](VcdWriter& w) { w.EmitPendingPortStartCheckpoint(); });
  }
};

TEST(VcdWriterInMemory, APortDumpStartsWithItsCheckpoint) {
  PortDump m;
  EXPECT_EQ(m.Started(), "#3\n$dumpports\n$end\n");
}

TEST(VcdWriterInMemory, AnUndrivenInputPortIsThreeStatedWithNoStrength) {
  PortDump m;
  Arena arena;
  Variable var;
  var.value = MakeLogic4Vec(arena, 1);
  var.value.words[0].bval = 1;
  VcdSignalSpec port{"a", 1, &var};
  port.direction = Direction::kInput;
  m.vcd.RegisterSignal(port);
  EXPECT_EQ(m.Added([](VcdWriter& vcd) { vcd.DumpAll(); }),
            "$dumpportsall\npZ00 <0\n$end\n");
}

TEST(VcdWriterInMemory, APortDumpDoesNotStartOnceDumpingIsOff) {
  PortDump m;
  m.vcd.DumpOff();
  EXPECT_EQ(m.Started(), "");
}

TEST(VcdWriterInMemory, APortDumpDoesNotStartAtTheSizeLimit) {
  PortDump m;
  m.vcd.WriteComment("held");
  m.vcd.SetSizeLimit(1);
  EXPECT_EQ(m.Started(),
            "$comment\n  Dump limit of 1 bytes reached, dumping stopped.\n"
            "$end\n");
}

TEST(VcdWriterInMemory, OnlyAnExtendedFileEndsWithItsCloseCommand) {
  const auto kClose = [](VcdWriter& vcd) { vcd.WriteVcdClose(9); };
  MemoryVcd four_state;
  EXPECT_EQ(four_state.Added(kClose), "");
  PortDump extended;
  EXPECT_EQ(extended.Added(kClose), "$vcdclose #9 $end\n");
}

struct ReportedVcd {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};

  std::unique_ptr<VcdWriter> On(std::unique_ptr<std::ostream> out) {
    auto vcd = std::make_unique<VcdWriter>(std::move(out));
    vcd->ReportFailuresTo(diag, "run.vcd");
    return vcd;
  }

  void ExpectOnlyError(const std::string& failure) {
    ASSERT_EQ(diag.Diagnostics().size(), 1U);
    EXPECT_TRUE(ReportedError(diag.Diagnostics(),
                              "VCD file 'run.vcd' " + failure, 0, ""));
  }
};

TEST(VcdWriterFailure, AFlushThatFailsIsReportedOnce) {
  ReportedVcd run;
  auto vcd = run.On(std::make_unique<std::ostream>(nullptr));
  vcd->Flush();
  run.ExpectOnlyError("was not written in full");
  vcd.reset();
  run.ExpectOnlyError("was not written in full");
}

TEST(VcdWriterFailure, AFileThatDoesNotCloseIsReported) {
  ReportedVcd run;
  run.On(std::make_unique<std::ofstream>()).reset();
  run.ExpectOnlyError("was not written in full");
}

TEST(VcdWriterFailure, WhatIsWrittenInFullIsNotReported) {
  ReportedVcd run;
  run.On(std::make_unique<std::ostringstream>())->Flush();
  EXPECT_TRUE(run.diag.Diagnostics().empty());
}

class StreamWithNoPosition : public std::streambuf {
 protected:
  int_type overflow(int_type ch) override { return traits_type::not_eof(ch); }
};

TEST(VcdWriterFailure, AStreamThatGivesNoSizeForTheLimitIsReported) {
  ReportedVcd run;
  StreamWithNoPosition endless;
  auto vcd = run.On(std::make_unique<std::ostream>(&endless));
  vcd->SetSizeLimit(1000000);
  vcd->DumpAllValues();
  run.ExpectOnlyError("gives no size to hold to its limit");
}

}  // namespace
