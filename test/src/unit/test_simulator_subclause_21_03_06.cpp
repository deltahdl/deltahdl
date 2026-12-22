#include <gtest/gtest.h>

#include <string>

#include "fixture_memory_files.h"
#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string RunWriting(const std::string& body, MemoryFiles& files) {
  return RunCapture(
      "module t;\n"
      "  initial begin\n" +
          body +
          "  end\n"
          "endmodule\n",
      files.f);
}

TEST(FlushToPipe, AFileDescriptorsBufferIsWritten) {
  MemoryFiles files;
  PipedText& flushed = files.Writes(0x80000003);
  PipedText& kept = files.Writes(0x80000004);
  RunWriting(
      "    $fwrite(32'h8000_0003, \"hi\");\n"
      "    $fwrite(32'h8000_0004, \"lo\");\n"
      "    $fflush(32'h8000_0003);\n",
      files);
  EXPECT_EQ(flushed.Arrived(), "hi");
  EXPECT_EQ(kept.Arrived(), "");
}

TEST(FlushToPipe, EveryOpenChannelOfTheMcdIsWritten) {
  MemoryFiles files;
  PipedText& first = files.WritesChannel(1);
  PipedText& second = files.WritesChannel(2);
  PipedText& unnamed = files.WritesChannel(3);
  RunWriting(
      "    $fwrite(32'h0000_000E, \"all\");\n"
      "    $fflush(32'h0000_0016);\n",
      files);
  EXPECT_EQ(first.Arrived(), "all");
  EXPECT_EQ(second.Arrived(), "all");
  EXPECT_EQ(unnamed.Arrived(), "");
}

TEST(FlushToPipe, NoArgumentWritesEveryOpenFile) {
  MemoryFiles files;
  PipedText& channel = files.WritesChannel(1);
  PipedText& descriptor = files.Writes(0x80000003);
  RunWriting(
      "    $fwrite(32'h0000_0002, \"mcd\");\n"
      "    $fwrite(32'h8000_0003, \"fd\");\n"
      "    $fflush();\n",
      files);
  EXPECT_EQ(channel.Arrived(), "mcd");
  EXPECT_EQ(descriptor.Arrived(), "fd");
}

TEST(FlushToPipe, ADescriptorThatIsNotOpenHasNothingToWrite) {
  MemoryFiles files;
  PipedText& other = files.Writes(0x80000003);
  EXPECT_EQ(RunWriting("    $fwrite(32'h8000_0003, \"hi\");\n"
                       "    $fflush(32'h8000_0009);\n"
                       "    $display(\"after\");\n",
                       files),
            "after\n");
  EXPECT_EQ(other.Arrived(), "");
}

}  // namespace
