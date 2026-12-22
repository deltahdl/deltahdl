#include <gtest/gtest.h>

#include <cstdint>
#include <fstream>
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
#include "fixture_memory_dump_run.h"
#include "fixture_memory_vcd.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "parser/ast_type.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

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

TEST(VcdDumpOfARun, OpensBeforeTheRunAndRecordsAllOfIt) {
  MemoryDumpRun run;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic a = 1'b1;\n"
      "  initial #3 a = 1'b0;\n"
      "endmodule\n",
      run.f);
  ASSERT_NE(design, nullptr);
  Lowerer(run.f.ctx, run.f.arena, run.f.diag).Lower(design);
  run.f.ctx.Vcd().SetDumpFileName("run.vcd");
  VcdWriter* vcd = run.f.ctx.OpenVcdDump("t", false, VcdFileType::kFourState);
  ASSERT_NE(vcd, nullptr);
  EXPECT_EQ(run.f.ctx.OpenVcdDump("t", false, VcdFileType::kFourState), vcd);
  run.f.scheduler.Run();
  run.f.ctx.CloseVcdDump();
  EXPECT_EQ(run.Names(), "run.vcd ");
  const std::string kValues = DumpedValues(run.OnlyFile());
  EXPECT_TRUE(kValues.starts_with("#0\n$dumpvars\n")) << kValues;
  EXPECT_TRUE(kValues.ends_with("#3\n0!\n")) << kValues;
}

}  // namespace
