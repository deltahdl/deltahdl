#include <gtest/gtest.h>

#include <vector>

#include "helpers_run_files.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

PLI_UINT32 fd_close_result = 1;
PLI_UINT32 mcd_close_result = 1;
PLI_UINT32 unopened_close_result = 0;

class CloseOfAFopenedFile : public RunFilesRun {
 protected:
  static PLI_INT32 CloseBoth(PLI_BYTE8*) {
    fd_close_result = vpi_mcd_close(DescriptorIn("top.fd"));
    mcd_close_result = vpi_mcd_close(DescriptorIn("top.mcd"));
    unopened_close_result = vpi_mcd_close(PLI_UINT32{1} << 20U);
    return 0;
  }
};

TEST_F(CloseOfAFopenedFile, BothFormsAreClosed) {
  RegisterTask("$close_both", &CloseBoth);
  Run("module top; integer fd, mcd;\n"
      "  initial begin\n"
      "    fd = $fopen(\"fd.txt\", \"w\");\n"
      "    mcd = $fopen(\"mcd.txt\");\n"
      "    $close_both;\n"
      "    $fdisplay(fd, \"after\");\n"
      "    $fdisplay(mcd, \"after\");\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(fd_close_result, 0u);
  EXPECT_EQ(mcd_close_result, 0u);
  EXPECT_EQ(unopened_close_result, PLI_UINT32{1} << 20U);
  EXPECT_EQ(FileText("fd.txt"), "");
  EXPECT_EQ(FileText("mcd.txt"), "");
}

constexpr PLI_UINT32 kUnopenedFd = SimContext::kFdMsb | 7u;

std::vector<PLI_UINT32> stream_close_results;
PLI_UINT32 unopened_fd_close_result = 0;

class CloseOfAStreamFd : public RunFilesRun {
 protected:
  static PLI_INT32 CloseStreams(PLI_BYTE8*) {
    for (const PLI_UINT32 kFd :
         {SimContext::kStdinFd, SimContext::kStdoutFd, SimContext::kStderrFd}) {
      stream_close_results.push_back(vpi_mcd_close(kFd));
    }
    unopened_fd_close_result = vpi_mcd_close(kUnopenedFd);
    return 0;
  }
};

TEST_F(CloseOfAStreamFd, NeitherAStreamNorAnUnopenedFdIsClosed) {
  RegisterTask("$close_streams", &CloseStreams);
  Run("module top; initial $close_streams; endmodule\n");
  EXPECT_EQ(
      stream_close_results,
      (std::vector<PLI_UINT32>{SimContext::kStdinFd, SimContext::kStdoutFd,
                               SimContext::kStderrFd}));
  EXPECT_EQ(unopened_fd_close_result, kUnopenedFd);
}

}  // namespace
}  // namespace delta
