#include <gtest/gtest.h>

#include <cstdarg>
#include <string>

#include "helpers_captured_output.h"
#include "helpers_run_files.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

PLI_INT32 CallWithStartedVarargs(const char* format, ...) {
  va_list ap{};
  va_start(ap, format);
  PLI_INT32 written = vpi_vprintf(const_cast<PLI_BYTE8*>(format), ap);
  va_end(ap);
  return written;
}

class VprintfInARun : public RunFilesRun {
 protected:
  static PLI_INT32 WriteThroughAStartedList(PLI_BYTE8*) {
    CallWithStartedVarargs("vprinted %d of %s\n", 3, "four");
    return 0;
  }
};

TEST_F(VprintfInARun, TheTextReachesTheOutputChannelAndTheCurrentLogFile) {
  RegisterTask("$vprint", &WriteThroughAStartedList);
  vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
  CaptureStdout();
  Run("module top; initial begin\n"
      "  $log(\"vprintf.log\");\n"
      "  $display(\"first\");\n"
      "  $vprint;\n"
      "  $display(\"last\");\n"
      "end endmodule\n");
  vpi_.ConnectOutputChannel(nullptr);
  const std::string kExpected = "first\nvprinted 3 of four\nlast\n";
  EXPECT_EQ(GetCapturedStdout(), kExpected);
  EXPECT_EQ(FileText("vprintf.log"), kExpected);
}

}  // namespace
}  // namespace delta
