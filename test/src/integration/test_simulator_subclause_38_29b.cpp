#include <gtest/gtest.h>

#include <cstdarg>
#include <cstdio>
#include <string>

#include "helpers_captured_output.h"
#include "helpers_run_files.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

constexpr PLI_INT32 kNotPrinted = -2;
PLI_INT32 print_result = kNotPrinted;

PLI_INT32 PrintThroughAList(PLI_UINT32 mcd, const char* format, ...) {
  va_list args{};
  va_start(args, format);
  const PLI_INT32 kCount = vpi_mcd_vprintf(mcd, VpiText(format), args);
  va_end(args);
  return kCount;
}

PLI_INT32 PrintAfterTakingOne(PLI_UINT32 mcd, const char* format, ...) {
  va_list args{};
  va_start(args, format);
  static_cast<void>(va_arg(args, int));
  const PLI_INT32 kCount = vpi_mcd_vprintf(mcd, VpiText(format), args);
  va_end(args);
  return kCount;
}

class VprintfInARun : public RunFilesRun {
 protected:
  void SetUp() override {
    RunFilesRun::SetUp();
    print_result = kNotPrinted;
  }

  void RunWithChannelOneConnected(const std::string& src) {
    vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
    Run(src);
    vpi_.ConnectOutputChannel(nullptr);
  }

  static PLI_INT32 PrintToAnFd(PLI_BYTE8*) {
    print_result = PrintThroughAList(DescriptorIn("top.fd"), "stray %d", 1);
    return 0;
  }

  static PLI_INT32 PrintToTheDesignsMcd(PLI_BYTE8*) {
    print_result = PrintThroughAList(DescriptorIn("top.mcd"), "design %d\n", 3);
    return 0;
  }

  static PLI_INT32 PrintToBothOpeners(PLI_BYTE8*) {
    const PLI_UINT32 kVpi = vpi_mcd_open(VpiText("v.txt"));
    print_result =
        PrintThroughAList(kVpi | DescriptorIn("top.mcd"), "both %d\n", 4);
    vpi_mcd_close(kVpi);
    return 0;
  }

  static PLI_INT32 PrintBeside(PLI_BYTE8*) {
    PrintThroughAList(DescriptorIn("top.mcd") << 1U, "stray %d", 5);
    return 0;
  }

  static PLI_INT32 PrintToChannelOneAndAFile(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("f.txt"));
    print_result = PrintThroughAList(1u | kMcd, "both %d\n", 2);
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintFromAPartlyConsumedList(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("p.txt"));
    print_result = PrintAfterTakingOne(kMcd, "%d-%d", 11, 22, 33);
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintAnEmptyFormat(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("empty.txt"));
    print_result = PrintThroughAList(kMcd, "");
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintWithoutAFormat(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("none.txt"));
    print_result = PrintThroughAList(kMcd, nullptr);
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintToAnFdOverOpenChannels(PLI_BYTE8*) {
    const PLI_UINT32 kVpi = vpi_mcd_open(VpiText("v.txt"));
    print_result =
        PrintThroughAList((PLI_UINT32{1} << 31U) | 1u | kVpi, "n=%d", 9);
    vpi_mcd_close(kVpi);
    return 0;
  }
};

constexpr const char* kDesignMcd =
    "module top; integer mcd;\n"
    "  initial begin\n"
    "    mcd = $fopen(\"d.txt\");\n"
    "    $print;\n"
    "    $fclose(mcd);\n"
    "  end\n"
    "endmodule\n";

TEST_F(VprintfInARun, AnFdFromTheDesignIsNotWritten) {
  RegisterTask("$print", &PrintToAnFd);
  Run("module top; integer fd;\n"
      "  initial begin\n"
      "    fd = $fopen(\"fd.txt\", \"w\");\n"
      "    $print;\n"
      "    $fclose(fd);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(FileText("fd.txt"), "");
}

TEST_F(VprintfInARun, TheDesignsMcdReceivesTheText) {
  RegisterTask("$print", &PrintToTheDesignsMcd);
  Run(kDesignMcd);
  EXPECT_EQ(print_result, 9);
  EXPECT_EQ(FileText("d.txt"), "design 3\n");
}

TEST_F(VprintfInARun, AVpiMcdOredWithTheDesignsWritesBothFiles) {
  RegisterTask("$print", &PrintToBothOpeners);
  Run(kDesignMcd);
  EXPECT_EQ(print_result, 7);
  EXPECT_EQ(FileText("d.txt"), "both 4\n");
  EXPECT_EQ(FileText("v.txt"), "both 4\n");
}

TEST_F(VprintfInARun, AChannelWithNoFileWritesNowhere) {
  RegisterTask("$print", &PrintBeside);
  Run(kDesignMcd);
  EXPECT_EQ(FileText("d.txt"), "");
}

TEST_F(VprintfInARun, ChannelOneAndAFileEachReceiveTheTextOnce) {
  RegisterTask("$print", &PrintToChannelOneAndAFile);
  CaptureStdout();
  RunWithChannelOneConnected(
      "module top; initial begin $log(\"run.log\"); $print; end endmodule\n");
  const std::string kOut = GetCapturedStdout();
  EXPECT_EQ(print_result, 7);
  EXPECT_EQ(kOut, "both 2\n");
  EXPECT_EQ(FileText("run.log"), "both 2\n");
  EXPECT_EQ(FileText("f.txt"), "both 2\n");
}

TEST_F(VprintfInARun, APartlyConsumedListFormatsFromItsCurrentPosition) {
  RegisterTask("$print", &PrintFromAPartlyConsumedList);
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(print_result, 5);
  EXPECT_EQ(FileText("p.txt"), "22-33");
}

TEST_F(VprintfInARun, AnEmptyFormatWritesNothingAndReturnsZero) {
  RegisterTask("$print", &PrintAnEmptyFormat);
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(print_result, 0);
  EXPECT_EQ(FileText("empty.txt"), "");
}

TEST_F(VprintfInARun, AMissingFormatWritesNothingAndReturnsEof) {
  RegisterTask("$print", &PrintWithoutAFormat);
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(print_result, EOF);
  EXPECT_EQ(FileText("none.txt"), "");
}

TEST_F(VprintfInARun, AnFdWritesNoneOfTheChannelsItsLowerBitsWouldName) {
  RegisterTask("$print", &PrintToAnFdOverOpenChannels);
  CaptureStdout();
  RunWithChannelOneConnected("module top; initial $print; endmodule\n");
  const std::string kOut = GetCapturedStdout();
  EXPECT_EQ(print_result, 0);
  EXPECT_EQ(FileText("v.txt"), "");
  EXPECT_EQ(kOut.find("n=9"), std::string::npos);
}

}  // namespace
}  // namespace delta
