#include <gtest/gtest.h>

#include <bit>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>

#include "elaborator/rtlir.h"
#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "helpers_run_files.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

std::string& McdFilePath() {
  static std::string path;
  return path;
}

PLI_INT32 WriteThroughAnMcd(PLI_BYTE8*) {
  PLI_UINT32 mcd = vpi_mcd_open(VpiText(McdFilePath().c_str()));
  vpi_mcd_printf(mcd, VpiText("line %d\n"), 1);
  vpi_mcd_printf(mcd, VpiText("line %d\n"), 2);
  vpi_mcd_close(mcd);
  return 0;
}

class McdFilesOfARun : public VpiDesignRun {};

TEST_F(McdFilesOfARun, TextPrintedOnAnMcdReachesItsFile) {
  McdFilePath() = ::testing::TempDir() + "mcd_files_of_a_run.txt";
  std::remove(McdFilePath().c_str());
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$write_mcd");
  data.calltf = &WriteThroughAnMcd;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
  Run("module top; initial $write_mcd; endmodule\n");
  std::ifstream file(McdFilePath());
  std::stringstream text;
  text << file.rdbuf();
  EXPECT_EQ(text.str(), "line 1\nline 2\n");
  std::remove(McdFilePath().c_str());
}

PLI_INT32 WriteThroughAnMcdLeftOpen(PLI_BYTE8*) {
  PLI_UINT32 mcd = vpi_mcd_open(VpiText(McdFilePath().c_str()));
  vpi_mcd_printf(mcd, VpiText("left open\n"));
  return 0;
}

TEST(McdFilesOfAContext, AFileLeftOpenIsClosedWithTheTool) {
  McdFilePath() = ::testing::TempDir() + "mcd_left_open.txt";
  std::remove(McdFilePath().c_str());
  {
    VpiContext vpi_ctx;
    const VpiContextInstallation kInstalled(vpi_ctx);
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$write_mcd_left_open");
    data.calltf = &WriteThroughAnMcdLeftOpen;
    ASSERT_NE(vpi_register_systf(&data), nullptr);
    SimFixture f;
    RtlirDesign* design = ElaborateSrc(
        "module top; initial $write_mcd_left_open; endmodule\n", f);
    ASSERT_NE(design, nullptr);
    LowerAndRun(design, f);
  }
  std::ifstream file(McdFilePath());
  std::stringstream text;
  text << file.rdbuf();
  EXPECT_EQ(text.str(), "left open\n");
  std::remove(McdFilePath().c_str());
}

PLI_UINT32 reopened = 0;
PLI_UINT32 fresh = 0;

class ChannelsSharedWithFopen : public RunFilesRun {
 protected:
  static PLI_INT32 OpenAlongside(PLI_BYTE8*) {
    reopened = vpi_mcd_open(VpiText("design.txt"));
    fresh = vpi_mcd_open(VpiText("application.txt"));
    vpi_mcd_printf(DescriptorIn("top.mcd"), VpiText("from vpi\n"));
    s_vpi_value value = {};
    value.format = vpiIntVal;
    value.value.integer = static_cast<PLI_INT32>(fresh);
    vpi_put_value(vpi_handle_by_name(VpiText("top.from_vpi"), nullptr), &value,
                  nullptr, vpiNoDelay);
    return 0;
  }
};

TEST_F(ChannelsSharedWithFopen, EachSideWritesThroughTheOthersMcd) {
  RegisterTask("$open_alongside", &OpenAlongside);
  Run("module top; integer mcd, from_vpi;\n"
      "  initial begin\n"
      "    mcd = $fopen(\"design.txt\");\n"
      "    $open_alongside;\n"
      "    $fdisplay(from_vpi, \"from the design\");\n"
      "    $fclose(mcd | from_vpi);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(reopened, DescriptorIn("top.mcd"));
  EXPECT_NE(fresh, 0u);
  EXPECT_NE(fresh, reopened);
  EXPECT_EQ(FileText("design.txt"), "from vpi\n");
  EXPECT_EQ(FileText("application.txt"), "from the design\n");
}

PLI_UINT32 beside_fd = 0;
PLI_UINT32 beside_fd_again = 0;

class ChannelBesideAnFd : public RunFilesRun {
 protected:
  static PLI_INT32 OpenTheFdsFile(PLI_BYTE8*) {
    beside_fd = vpi_mcd_open(VpiText("as_fd.txt"));
    beside_fd_again = vpi_mcd_open(VpiText("as_fd.txt"));
    return 0;
  }
};

TEST_F(ChannelBesideAnFd, AnFdsFileIsOpenedOnAChannelOfItsOwn) {
  RegisterTask("$open_fds_file", &OpenTheFdsFile);
  Run("module top; integer fd;\n"
      "  initial begin\n"
      "    fd = $fopen(\"as_fd.txt\", \"w\");\n"
      "    $open_fds_file;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_NE(beside_fd, 0u);
  EXPECT_TRUE(std::has_single_bit(beside_fd));
  EXPECT_EQ(beside_fd & (SimContext::kFdMsb | 1u), 0u);
  EXPECT_NE(beside_fd, DescriptorIn("top.fd"));
}

TEST_F(ChannelBesideAnFd, AReopenOfAnFdsFileGivesItsChannelAgain) {
  RegisterTask("$open_fds_file", &OpenTheFdsFile);
  Run("module top; integer fd;\n"
      "  initial begin\n"
      "    fd = $fopen(\"as_fd.txt\", \"w\");\n"
      "    $open_fds_file;\n"
      "  end\n"
      "endmodule\n");
  ASSERT_NE(beside_fd, 0u);
  EXPECT_EQ(beside_fd_again, beside_fd);
}

}  // namespace
}  // namespace delta
