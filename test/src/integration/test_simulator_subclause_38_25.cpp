#include <gtest/gtest.h>

#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>

#include "helpers_run_files.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

PLI_INT32 run_flush_result = 1;
std::string text_after_flush;
std::string vpi_text_after_flush;

std::string TextNow(const char* name) {
  std::ifstream file(name);
  std::stringstream text;
  text << file.rdbuf();
  return text.str();
}

class FlushOfAFopenedFile : public RunFilesRun {
 protected:
  void SetUp() override {
    RunFilesRun::SetUp();
    run_flush_result = 1;
    text_after_flush.clear();
    vpi_text_after_flush.clear();
  }

  static PLI_INT32 FlushIt(PLI_BYTE8*) {
    run_flush_result = vpi_mcd_flush(DescriptorIn("top.mcd"));
    text_after_flush = TextNow("mcd.txt");
    return 0;
  }

  static PLI_INT32 FlushWithChannelOne(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("v.txt"));
    vpi_mcd_printf(kMcd, VpiText("user"));
    vpi_mcd_printf(1u, VpiText("tool\n"));
    run_flush_result = vpi_mcd_flush(1u | kMcd);
    vpi_text_after_flush = TextNow("v.txt");
    return 0;
  }
};

TEST_F(FlushOfAFopenedFile, ItsTextIsInTheFile) {
  RegisterTask("$flush_it", &FlushIt);
  Run("module top; integer mcd;\n"
      "  initial begin\n"
      "    mcd = $fopen(\"mcd.txt\");\n"
      "    $fwrite(mcd, \"before\");\n"
      "    $flush_it;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(run_flush_result, 0);
  EXPECT_EQ(text_after_flush, "before");
  EXPECT_EQ(FileText("mcd.txt"), "before");
}

TEST_F(FlushOfAFopenedFile, ChannelOneAndAUserChannelAreFlushedInOneCall) {
  RegisterTask("$flush_both", &FlushWithChannelOne);
  Run("module top; initial $flush_both; endmodule\n");
  EXPECT_EQ(run_flush_result, 0);
  EXPECT_EQ(vpi_text_after_flush, "user");
  EXPECT_TRUE(vpi_.OutputChannelBuffer().empty());
  EXPECT_TRUE(vpi_.LogFileBuffer().empty());
  EXPECT_NE(vpi_.OutputChannelFlushed().find("tool"), std::string::npos);
}

PLI_INT32 unopened_flush_result = 1;
PLI_INT32 refused_flush_result = 0;

class FlushOfARunChannel : public RunFilesRun {
 protected:
  static PLI_INT32 FlushUnopened(PLI_BYTE8*) {
    unopened_flush_result = vpi_mcd_flush(PLI_UINT32{1} << 20);
    return 0;
  }
  static PLI_INT32 FlushRefused(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("/dev/full"));
    vpi_mcd_printf(kMcd, VpiText("lost"));
    refused_flush_result = vpi_mcd_flush(kMcd);
    vpi_mcd_close(kMcd);
    return 0;
  }
};

TEST_F(FlushOfARunChannel, AChannelWithNoFileFlushesWithoutError) {
  RegisterTask("$flush_unopened", &FlushUnopened);
  Run("module top; initial $flush_unopened; endmodule\n");
  EXPECT_EQ(unopened_flush_result, 0);
}

TEST_F(FlushOfARunChannel, AFlushTheFileRefusesIsReported) {
  if (!std::filesystem::exists("/dev/full")) GTEST_SKIP() << "no /dev/full";
  RegisterTask("$flush_refused", &FlushRefused);
  Run("module top; initial $flush_refused; endmodule\n");
  EXPECT_NE(refused_flush_result, 0);
}

}  // namespace
}  // namespace delta
