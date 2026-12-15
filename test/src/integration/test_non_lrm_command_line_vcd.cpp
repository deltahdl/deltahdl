#include <fcntl.h>
#include <gtest/gtest.h>
#include <sys/stat.h>
#include <unistd.h>

#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>

#include "driver/command_line_vcd.h"
#include "fixture_file_size_limit.h"
#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

struct CommandLineVcd : ::testing::Test {
  ScratchDir tmp;
  std::string file = (tmp.dir / "run.vcd").string();
  SimFixture f;

  void ExpectOnlyError(const std::string& message) {
    ASSERT_EQ(f.diag.Diagnostics().size(), 1U);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 0, ""));
  }
};

TEST_F(CommandLineVcd, IsWrittenWithoutAReport) {
  OpenCommandLineVcd(f.ctx, "top", file);
  f.ctx.CloseVcdDump();
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  std::ifstream in(file);
  std::ostringstream text;
  text << in.rdbuf();
  EXPECT_NE(text.str().find("$enddefinitions $end"), std::string::npos);
}

TEST_F(CommandLineVcd, ThatCannotBeOpenedIsReported) {
  file = (tmp.dir / "absent/run.vcd").string();
  OpenCommandLineVcd(f.ctx, "top", file);
  EXPECT_EQ(f.ctx.Vcd().GetVcdWriter(), nullptr);
  ExpectOnlyError("cannot open VCD file '" + file +
                  "': No such file or directory");
}

TEST_F(CommandLineVcd, WhoseLastWriteFailsIsReported) {
  OpenCommandLineVcd(f.ctx, "top", file);
  {
    const FileSizeLimit kLimit(16);
    f.ctx.CloseVcdDump();
  }
  ExpectOnlyError("VCD file '" + file + "' was not written in full");
}

TEST_F(CommandLineVcd, WhoseFlushFailsIsReportedOnce) {
  OpenCommandLineVcd(f.ctx, "top", file);
  {
    const FileSizeLimit kLimit(16);
    f.ctx.Vcd().GetVcdWriter()->Flush();
    EXPECT_TRUE(f.diag.HasErrors());
    f.ctx.CloseVcdDump();
  }
  ExpectOnlyError("VCD file '" + file + "' was not written in full");
}

TEST_F(CommandLineVcd, ThatGivesNoSizeForItsLimitIsReported) {
  ASSERT_EQ(mkfifo(file.c_str(), 0600), 0);
  const int kReader = ::open(file.c_str(), O_RDONLY | O_NONBLOCK);
  ASSERT_GE(kReader, 0);
  OpenCommandLineVcd(f.ctx, "top", file);
  f.ctx.Vcd().GetVcdWriter()->SetSizeLimit(1000000);
  f.ctx.Vcd().GetVcdWriter()->DumpAllValues();
  ExpectOnlyError("VCD file '" + file + "' gives no size to hold to its limit");
  f.ctx.CloseVcdDump();
  ::close(kReader);
}

}  // namespace
