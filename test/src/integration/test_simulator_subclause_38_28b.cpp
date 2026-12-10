#include <gtest/gtest.h>

#include <cstdio>
#include <filesystem>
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
PLI_UINT32 highest_channel = 0;

class PrintInARun : public RunFilesRun {
 protected:
  void SetUp() override {
    RunFilesRun::SetUp();
    print_result = kNotPrinted;
    highest_channel = 0;
  }

  void RunWithChannelOneConnected(const std::string& src) {
    vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
    Run(src);
    vpi_.ConnectOutputChannel(nullptr);
  }

  static PLI_INT32 PrintToBothOpeners(PLI_BYTE8*) {
    const PLI_UINT32 kVpi = vpi_mcd_open(VpiText("v.txt"));
    print_result =
        vpi_mcd_printf(kVpi | DescriptorIn("top.mcd"), VpiText("both\n"));
    vpi_mcd_close(kVpi);
    return 0;
  }

  static PLI_INT32 PrintToAnFd(PLI_BYTE8*) {
    const PLI_UINT32 kVpi = vpi_mcd_open(VpiText("v.txt"));
    vpi_mcd_printf(DescriptorIn("top.fd"), VpiText("stray-fd"));
    vpi_mcd_close(kVpi);
    return 0;
  }

  static PLI_INT32 PrintOnChannelOne(PLI_BYTE8*) {
    print_result = vpi_mcd_printf(1u, VpiText("to the log\n"));
    return 0;
  }

  static PLI_INT32 PrintToChannelOneAndAFile(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("f.txt"));
    print_result = vpi_mcd_printf(1u | kMcd, VpiText("once\n"));
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintConversions(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("conv.txt"));
    print_result = vpi_mcd_printf(kMcd, VpiText("%f|%e|%g|%c|%x|%o|%%"), 2.5,
                                  2.5, 0.0001, 'z', 255, 8);
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintWithFieldSpecs(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("spec.txt"));
    print_result =
        vpi_mcd_printf(kMcd, VpiText("[%5d][%-5s][%.3f][%08x][%+d][%*d]"), 42,
                       "ab", 2.5, 0xbeef, -7, 4, 9);
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintArguments(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("fmt.txt"));
    print_result = vpi_mcd_printf(kMcd, VpiText("%d-%s"), 42, "ok");
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintAnEmptyFormat(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("empty.txt"));
    print_result = vpi_mcd_printf(kMcd, VpiText(""));
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintWithoutAFormat(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("none.txt"));
    print_result = vpi_mcd_printf(kMcd, nullptr);
    vpi_mcd_close(kMcd);
    return 0;
  }

  static PLI_INT32 PrintOnTheHighestChannel(PLI_BYTE8*) {
    PLI_UINT32 opened = 0;
    for (int i = 0; i < 30; ++i) {
      const std::string kName = "c" + std::to_string(i) + ".txt";
      highest_channel = vpi_mcd_open(VpiText(kName.c_str()));
      opened |= highest_channel;
    }
    print_result = vpi_mcd_printf(highest_channel, VpiText("top"));
    vpi_mcd_close(opened);
    return 0;
  }

  static PLI_INT32 PrintToAnFdOverOpenChannels(PLI_BYTE8*) {
    const PLI_UINT32 kVpi = vpi_mcd_open(VpiText("v.txt"));
    print_result = vpi_mcd_printf((PLI_UINT32{1} << 31U) | 1u | kVpi,
                                  VpiText("unwritten"));
    vpi_mcd_close(kVpi);
    return 0;
  }

  static PLI_INT32 PrintToAFullDevice(PLI_BYTE8*) {
    const PLI_UINT32 kMcd = vpi_mcd_open(VpiText("/dev/full"));
    print_result = vpi_mcd_printf(kMcd, VpiText("lost"));
    vpi_mcd_close(kMcd);
    return 0;
  }
};

TEST_F(PrintInARun, ADesignMcdOredWithAVpiMcdWritesBothFiles) {
  RegisterTask("$print", &PrintToBothOpeners);
  Run("module top; integer mcd;\n"
      "  initial begin\n"
      "    mcd = $fopen(\"d.txt\");\n"
      "    $print;\n"
      "    $fclose(mcd);\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(print_result, 5);
  EXPECT_EQ(FileText("d.txt"), "both\n");
  EXPECT_EQ(FileText("v.txt"), "both\n");
}

TEST_F(PrintInARun, AnFdFromTheDesignIsWrittenNowhere) {
  RegisterTask("$print", &PrintToAnFd);
  CaptureStdout();
  Run("module top; integer fd;\n"
      "  initial begin\n"
      "    fd = $fopen(\"fd.txt\", \"w\");\n"
      "    $print;\n"
      "    $fclose(fd);\n"
      "  end\n"
      "endmodule\n");
  const std::string kOut = GetCapturedStdout();
  EXPECT_EQ(FileText("fd.txt"), "");
  EXPECT_EQ(FileText("v.txt"), "");
  EXPECT_EQ(kOut.find("stray-fd"), std::string::npos);
  EXPECT_EQ((vpi_.OutputChannelBuffer() + vpi_.OutputChannelFlushed() +
             vpi_.LogFileBuffer() + vpi_.LogFileFlushed())
                .find("stray-fd"),
            std::string::npos);
}

TEST_F(PrintInARun, ChannelOneReachesTheCurrentLogFile) {
  RegisterTask("$print", &PrintOnChannelOne);
  vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
  CaptureStdout();
  Run("module top; initial begin\n"
      "  $log(\"run.log\");\n"
      "  $display(\"before\"); $print; $display(\"after\");\n"
      "end endmodule\n");
  vpi_.ConnectOutputChannel(nullptr);
  const std::string kOut = GetCapturedStdout();
  EXPECT_EQ(print_result, 11);
  EXPECT_EQ(kOut, "before\nto the log\nafter\n");
  EXPECT_EQ(FileText("run.log"), "before\nto the log\nafter\n");
}

TEST_F(PrintInARun, ChannelOneAndAFileEachReceiveTheTextOnce) {
  RegisterTask("$print", &PrintToChannelOneAndAFile);
  CaptureStdout();
  RunWithChannelOneConnected(
      "module top; initial begin $log(\"run.log\"); $print; end endmodule\n");
  const std::string kOut = GetCapturedStdout();
  EXPECT_EQ(print_result, 5);
  EXPECT_EQ(kOut, "once\n");
  EXPECT_EQ(FileText("run.log"), "once\n");
  EXPECT_EQ(FileText("f.txt"), "once\n");
}

TEST_F(PrintInARun, OtherConversionsExpandLikeFprintf) {
  RegisterTask("$print", &PrintConversions);
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(print_result, 38);
  EXPECT_EQ(FileText("conv.txt"), "2.500000|2.500000e+00|0.0001|z|ff|10|%");
}

TEST_F(PrintInARun, WidthPrecisionAndFlagsExpandLikeFprintf) {
  RegisterTask("$print", &PrintWithFieldSpecs);
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(print_result, 41);
  EXPECT_EQ(FileText("spec.txt"), "[   42][ab   ][2.500][0000beef][-7][   9]");
}

TEST_F(PrintInARun, TheArgumentsFillTheFormatLikeCFprintf) {
  RegisterTask("$print", &PrintArguments);
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(print_result, 5);
  EXPECT_EQ(FileText("fmt.txt"), "42-ok");
}

TEST_F(PrintInARun, AnEmptyFormatWritesNothingAndReturnsZero) {
  RegisterTask("$print", &PrintAnEmptyFormat);
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(print_result, 0);
  EXPECT_EQ(FileText("empty.txt"), "");
}

TEST_F(PrintInARun, AMissingFormatWritesNothingAndReturnsEof) {
  RegisterTask("$print", &PrintWithoutAFormat);
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(print_result, EOF);
  EXPECT_EQ(FileText("none.txt"), "");
}

TEST_F(PrintInARun, TheHighestChannelReceivesTheText) {
  RegisterTask("$print", &PrintOnTheHighestChannel);
  CaptureStdout();
  RunWithChannelOneConnected("module top; initial $print; endmodule\n");
  const std::string kOut = GetCapturedStdout();
  EXPECT_EQ(highest_channel, PLI_UINT32{1} << 30U);
  EXPECT_EQ(print_result, 3);
  EXPECT_EQ(FileText("c29.txt"), "top");
  EXPECT_EQ(FileText("c28.txt"), "");
  EXPECT_EQ(kOut.find("top"), std::string::npos);
}

TEST_F(PrintInARun, AnFdWritesNoneOfTheChannelsItsLowerBitsWouldName) {
  RegisterTask("$print", &PrintToAnFdOverOpenChannels);
  CaptureStdout();
  RunWithChannelOneConnected("module top; initial $print; endmodule\n");
  const std::string kOut = GetCapturedStdout();
  EXPECT_EQ(print_result, 0);
  EXPECT_EQ(FileText("v.txt"), "");
  EXPECT_EQ(kOut.find("unwritten"), std::string::npos);
}

TEST_F(PrintInARun, DISABLED_AWriteTheFileRefusesReturnsEof) {
  if (!std::filesystem::exists("/dev/full")) GTEST_SKIP() << "no /dev/full";
  RegisterTask("$print", &PrintToAFullDevice);
  Run("module top; initial $print; endmodule\n");
  EXPECT_EQ(print_result, EOF);
}

}  // namespace
}  // namespace delta
