#include <gtest/gtest.h>

#include <cstdarg>
#include <cstdio>
#include <string>

#include "helpers_captured_output.h"
#include "helpers_run_files.h"
#include "simulator/sim_context.h"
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

struct ListCounts {
  PLI_INT32 missing = 0;
  PLI_INT32 empty = -1;
  PLI_INT32 failed = 0;
  PLI_INT32 converted = 0;
  PLI_INT32 wide = 0;
};

ListCounts list_counts;

const std::string& WideText() {
  static const std::string kText(9000, 'r');
  return kText;
}

class VprintfInARun : public RunFilesRun {
 protected:
  static PLI_INT32 WriteThroughAStartedList(PLI_BYTE8*) {
    CallWithStartedVarargs("vprinted %d of %s\n", 3, "four");
    return 0;
  }

  static PLI_INT32 ListEveryForm(PLI_BYTE8*) {
    list_counts.missing = CallWithStartedVarargs(nullptr);
    list_counts.empty = CallWithStartedVarargs("");
    list_counts.failed = CallWithStartedVarargs("%ls", L"\u6587");
    list_counts.converted =
        CallWithStartedVarargs("%o|%X|%-4s|%+.1e|%5.1f|%u\n", 8, 3054, "ab",
                               12345.678, 2.3, 4000000000U);
    list_counts.wide =
        CallWithStartedVarargs("%s%4000d\n", WideText().c_str(), 5);
    return 0;
  }

  std::string StdoutOfEveryList() {
    list_counts = {};
    RegisterTask("$list_every_form", &ListEveryForm);
    vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
    CaptureStdout();
    Run("module top; initial $list_every_form; endmodule\n");
    vpi_.ConnectOutputChannel(nullptr);
    return GetCapturedStdout();
  }

  static std::string ConvertedList() {
    return "10|BEE|ab  |+1.2e+04|  2.3|4000000000\n";
  }

  static std::string WideList() {
    return WideText() + std::string(3999, ' ') + "5\n";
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

TEST_F(VprintfInARun, OnlyTheListsThatExpandReachTheOutputChannel) {
  EXPECT_EQ(StdoutOfEveryList(), ConvertedList() + WideList());
}

TEST_F(VprintfInARun, AMissingOrFailedListReturnsEofAndAnEmptyOneZero) {
  StdoutOfEveryList();
  EXPECT_EQ(list_counts.missing, EOF);
  EXPECT_EQ(list_counts.empty, 0);
  EXPECT_EQ(list_counts.failed, EOF);
}

TEST_F(VprintfInARun, EachExpandedListReturnsTheCountOfItsText) {
  StdoutOfEveryList();
  EXPECT_EQ(list_counts.converted,
            static_cast<PLI_INT32>(ConvertedList().size()));
  EXPECT_EQ(list_counts.wide, static_cast<PLI_INT32>(WideList().size()));
}

}  // namespace
}  // namespace delta
