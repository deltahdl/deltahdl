#include <gtest/gtest.h>

#include <cstdio>
#include <string>

#include "helpers_captured_output.h"
#include "helpers_run_files.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

struct PrintCounts {
  PLI_INT32 missing = 0;
  PLI_INT32 empty = -1;
  PLI_INT32 failed = 0;
  PLI_INT32 converted = 0;
  PLI_INT32 long_text = 0;
};

PrintCounts counts;

const std::string& LongText() {
  static const std::string kText(8192, 'q');
  return kText;
}

class PrintfInARun : public RunFilesRun {
 protected:
  static PLI_INT32 PrintALine(PLI_BYTE8*) {
    vpi_printf(VpiText("printed %d\n"), 5);
    return 0;
  }

  static PLI_INT32 PrintEveryForm(PLI_BYTE8*) {
    counts.missing = vpi_printf(nullptr);
    counts.empty = vpi_printf(VpiText(""));
    counts.failed = vpi_printf(VpiText("%ls"), L"\u4e2d");
    counts.converted =
        vpi_printf(VpiText("%%|%c|%x|%-5d|%05d|%+d|% d|%#x|%.2f|%.2s\n"), 'z',
                   255, -5, 42, 3, 4, 31, 3.14159, "abc");
    counts.long_text =
        vpi_printf(VpiText("%s|%5000d\n"), LongText().c_str(), 7);
    return 0;
  }

  std::string StdoutOfEveryForm() {
    counts = {};
    RegisterTask("$print_every_form", &PrintEveryForm);
    vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
    CaptureStdout();
    Run("module top; initial $print_every_form; endmodule\n");
    vpi_.ConnectOutputChannel(nullptr);
    return GetCapturedStdout();
  }

  static std::string ConvertedLine() {
    return "%|z|ff|-5   |00042|+3| 4|0x1f|3.14|ab\n";
  }

  static std::string LongLine() {
    return LongText() + "|" + std::string(4999, ' ') + "7\n";
  }
};

TEST_F(PrintfInARun, TheTextReachesTheCurrentLogFileInOrder) {
  RegisterTask("$print", &PrintALine);
  vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
  CaptureStdout();
  Run("module top; initial begin\n"
      "  $log(\"run.log\");\n"
      "  $display(\"before\"); $print; $display(\"after\");\n"
      "end endmodule\n");
  vpi_.ConnectOutputChannel(nullptr);
  const std::string kOut = GetCapturedStdout();
  EXPECT_EQ(kOut, "before\nprinted 5\nafter\n");
  EXPECT_EQ(FileText("run.log"), "before\nprinted 5\nafter\n");
}

TEST_F(PrintfInARun, OnlyTheFormsThatExpandReachTheOutputChannel) {
  EXPECT_EQ(StdoutOfEveryForm(), ConvertedLine() + LongLine());
}

TEST_F(PrintfInARun, AMissingOrFailedFormatReturnsEofAndAnEmptyOneZero) {
  StdoutOfEveryForm();
  EXPECT_EQ(counts.missing, EOF);
  EXPECT_EQ(counts.empty, 0);
  EXPECT_EQ(counts.failed, EOF);
}

TEST_F(PrintfInARun, EachExpandedFormReturnsTheCountOfItsText) {
  StdoutOfEveryForm();
  EXPECT_EQ(counts.converted, static_cast<PLI_INT32>(ConvertedLine().size()));
  EXPECT_EQ(counts.long_text, static_cast<PLI_INT32>(LongLine().size()));
}

}  // namespace
}  // namespace delta
