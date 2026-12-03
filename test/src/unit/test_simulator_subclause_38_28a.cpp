#include <gtest/gtest.h>

#include <cstdio>

#include "fixture_vpi_run.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

constexpr PLI_UINT32 kChannelWithNoFile = PLI_UINT32{1} << 20;

class VpiMcdPrintfWithoutARun : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext vpi_ctx_;
};

TEST_F(VpiMcdPrintfWithoutARun, AMissingFormatReturnsEof) {
  EXPECT_EQ(vpi_mcd_printf(kChannelWithNoFile, nullptr), EOF);
}

TEST_F(VpiMcdPrintfWithoutARun, AnFdDescriptorReturnsZero) {
  EXPECT_EQ(vpi_mcd_printf(PLI_UINT32{1} << 31, VpiText("to fd")), 0);
}

TEST_F(VpiMcdPrintfWithoutARun, AUserChannelReturnsTheCharacterCount) {
  EXPECT_EQ(vpi_mcd_printf(kChannelWithNoFile, VpiText("%d-%s"), 42, "ok"), 5);
}

constexpr PLI_INT32 kNotPrinted = -2;
PLI_INT32 run_print_result = kNotPrinted;

PLI_INT32 PrintToAChannelWithNoFile(PLI_BYTE8*) {
  run_print_result = vpi_mcd_printf(kChannelWithNoFile, VpiText("abc"));
  return 0;
}

class VpiMcdPrintfInARun : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    run_print_result = kNotPrinted;
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$print");
    data.calltf = &PrintToAChannelWithNoFile;
    ASSERT_NE(vpi_register_systf(&data), nullptr);
  }
};

TEST_F(VpiMcdPrintfInARun, AChannelWithNoFileReturnsTheCharacterCount) {
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(run_print_result, 3);
}

}  // namespace
}  // namespace delta
