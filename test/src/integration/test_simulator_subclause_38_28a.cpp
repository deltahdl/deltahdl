#include <gtest/gtest.h>

#include "helpers_run_files.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class PrintOnARunChannel : public RunFilesRun {
 protected:
  static PLI_INT32 PrintBeside(PLI_BYTE8*) {
    vpi_mcd_printf(DescriptorIn("top.mcd") << 1U, VpiText("stray"));
    return 0;
  }
};

TEST_F(PrintOnARunChannel, AChannelWithNoFileWritesNowhere) {
  RegisterTask("$print_beside", &PrintBeside);
  Run("module top; integer mcd;\n"
      "  initial begin\n"
      "    mcd = $fopen(\"kept.txt\");\n"
      "    $print_beside;\n"
      "    $fclose(mcd);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(FileText("kept.txt"), "");
}

}  // namespace
}  // namespace delta
