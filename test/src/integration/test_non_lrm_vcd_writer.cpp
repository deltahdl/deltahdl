#include <fcntl.h>
#include <gtest/gtest.h>
#include <sys/stat.h>
#include <unistd.h>

#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>

#include "fixture_file_size_limit.h"
#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

struct VcdDumpFile : ::testing::Test {
  ScratchDir tmp;
  std::string file = (tmp.dir / "run.vcd").string();
  SimFixture f;

  VcdWriter* Open() {
    f.ctx.Vcd().SetDumpFileName(file);
    return f.ctx.OpenVcdDump("top", false, VcdFileType::kFourState);
  }

  void OpenReported() {
    VcdWriter* vcd = Open();
    ASSERT_NE(vcd, nullptr);
    vcd->ReportFailuresTo(f.diag, file);
  }

  void ExpectOnlyError(const std::string& failure) {
    ASSERT_EQ(f.diag.Diagnostics().size(), 1U);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "VCD file '" + file + "' " + failure, 0, ""));
  }
};

TEST_F(VcdDumpFile, IsWrittenWithoutAReport) {
  OpenReported();
  f.ctx.CloseVcdDump();
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  std::ifstream in(file);
  std::ostringstream text;
  text << in.rdbuf();
  EXPECT_NE(text.str().find("$enddefinitions $end"), std::string::npos);
}

TEST_F(VcdDumpFile, ThatCannotBeOpenedGivesNoWriter) {
  file = (tmp.dir / "absent/run.vcd").string();
  EXPECT_EQ(Open(), nullptr);
  EXPECT_EQ(f.ctx.Vcd().GetVcdWriter(), nullptr);
}

TEST_F(VcdDumpFile, WhoseLastWriteFailsIsReported) {
  OpenReported();
  {
    const FileSizeLimit kLimit(16);
    f.ctx.CloseVcdDump();
  }
  ExpectOnlyError("was not written in full");
}

TEST_F(VcdDumpFile, WhoseFlushFailsIsReportedOnce) {
  OpenReported();
  {
    const FileSizeLimit kLimit(16);
    f.ctx.Vcd().GetVcdWriter()->Flush();
    ExpectOnlyError("was not written in full");
    f.ctx.CloseVcdDump();
  }
  ExpectOnlyError("was not written in full");
}

TEST_F(VcdDumpFile, ThatGivesNoSizeForItsLimitIsReported) {
  ASSERT_EQ(mkfifo(file.c_str(), 0600), 0);
  const int kReader = ::open(file.c_str(), O_RDONLY | O_NONBLOCK);
  ASSERT_GE(kReader, 0);
  OpenReported();
  f.ctx.Vcd().GetVcdWriter()->SetSizeLimit(1000000);
  f.ctx.Vcd().GetVcdWriter()->DumpAllValues();
  ExpectOnlyError("gives no size to hold to its limit");
  f.ctx.CloseVcdDump();
  ::close(kReader);
}

}  // namespace
