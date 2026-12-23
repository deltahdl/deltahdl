#include <fcntl.h>
#include <gtest/gtest.h>
#include <stdio.h>

#include <array>
#include <cstdio>
#include <string>

#include "fixture_memory_files.h"
#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string Written(const std::string& declarations, const std::string& body) {
  MemoryFiles files;
  const PipedText& text = files.Writes(0x80000003);
  RunCapture(
      "module t;\n"
      "  integer fd = 32'h8000_0003;\n" +
          declarations + "  initial begin\n" + body +
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      files.f);
  return text.Arrived();
}

TEST(FileOutputInMemory, EachDisplayFormUsesTheRadixOfItsName) {
  EXPECT_EQ(Written("  bit [7:0] v = 8'd200;\n",
                    "    $fdisplay(fd, v);\n"
                    "    $fdisplayb(fd, v);\n"
                    "    $fdisplayh(fd, v);\n"
                    "    $fdisplayo(fd, v);\n"),
            "200\n11001000\nc8\n310\n");
}

TEST(FileOutputInMemory, EachWriteFormUsesTheRadixOfItsNameAndNoNewline) {
  EXPECT_EQ(Written("  bit [7:0] v = 8'd200;\n",
                    "    $fwrite(fd, v, \" \");\n"
                    "    $fwriteb(fd, v, \" \");\n"
                    "    $fwriteh(fd, v, \" \");\n"
                    "    $fwriteo(fd, v);\n"),
            "200 11001000 c8 310");
}

TEST(FileOutputInMemory, EachStrobeFormWritesTheValueAtTheEndOfTheTimeStep) {
  EXPECT_EQ(Written("  bit [7:0] v = 8'd1;\n",
                    "    $fstrobe(fd, v);\n"
                    "    $fstrobeb(fd, v);\n"
                    "    $fstrobeh(fd, v);\n"
                    "    $fstrobeo(fd, v);\n"
                    "    v = 8'd200;\n"
                    "    #1;\n"),
            "200\n11001000\nc8\n310\n");
}

TEST(FileOutputInMemory, EveryMonitorFormIsActiveAtOnce) {
  EXPECT_EQ(Written("  bit [7:0] v = 8'd200;\n",
                    "    $fmonitor(fd, v);\n"
                    "    $fmonitorb(fd, v);\n"
                    "    $fmonitorh(fd, v);\n"
                    "    $fmonitoro(fd, v);\n"
                    "    #1;\n"),
            "200\n11001000\nc8\n310\n");
}

TEST(FileOutputInMemory, AMonitorWritesOnceForChangesTogetherAndNotForNone) {
  EXPECT_EQ(Written("  integer a = 0, b = 0;\n",
                    "    $fmonitor(fd, \"%0d %0d %0d\", a, b, a);\n"
                    "    #1 a = 1;\n"
                    "    b = 2;\n"
                    "    #1 a = 1;\n"
                    "    #1;\n"),
            "0 0 0\n1 2 1\n");
}

TEST(FileOutputInMemory, AMonitorFollowsAClassPropertyUntilTheClose) {
  EXPECT_EQ(Written("  class C;\n"
                    "    int x;\n"
                    "  endclass\n"
                    "  C h = new;\n",
                    "    $fmonitor(fd, \"%0d\", h.x);\n"
                    "    #1 h.x = 4;\n"
                    "    #1 $fclose(fd);\n"
                    "    h.x = 5;\n"
                    "    #1;\n"),
            "0\n4\n");
}

TEST(FileOutputInMemory, OutputToOredChannelsReachesEachOfThem) {
  MemoryFiles files;
  const PipedText& one = files.WritesChannel(1);
  const PipedText& two = files.WritesChannel(2);
  const PipedText& three = files.WritesChannel(3);
  RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    $fdisplay(32'd2 | 32'd8, \"both\");\n"
      "    $fclose(32'd2 | 32'd4 | 32'd8);\n"
      "  end\n"
      "endmodule\n",
      files.f);
  EXPECT_EQ(one.Arrived(), "both\n");
  EXPECT_EQ(two.Arrived(), "");
  EXPECT_EQ(three.Arrived(), "both\n");
}

TEST(FileOutputInMemory, OutputToAFileOpenForAppendArrivesAtOnce) {
  MemoryFiles files;
  const PipedText& text = files.Writes(0x80000003);
  std::FILE* file = files.f.ctx.FileTables().descriptors[0x80000003];
  ASSERT_EQ(fcntl(fileno(file), F_SETFL, O_APPEND), 0);
  RunCapture(
      "module t;\n"
      "  initial $fdisplay(32'h8000_0003, \"appended\");\n"
      "endmodule\n",
      files.f);
  EXPECT_EQ(text.Arrived(), "appended\n");
}

TEST(FileOutputInMemory, OutputReachesAFileHeldInABuffer) {
  std::array<char, 16> room{};
  MemoryFiles files;
  files.f.ctx.FileTables().descriptors[0x80000003] =
      fmemopen(room.data(), room.size(), "w");
  RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    $fdisplay(32'h8000_0003, \"held\");\n"
      "    $fclose(32'h8000_0003);\n"
      "  end\n"
      "endmodule\n",
      files.f);
  EXPECT_STREQ(room.data(), "held\n");
}

TEST(FileOutputInMemory, AnEscapeInALiteralIsWrittenAsItsCharacter) {
  EXPECT_EQ(Written("",
                    "    $fdisplay(fd, \"a\\tb\\101\\\\\");\n"
                    "    $fwrite(fd, \"\\x42\\n\");\n"
                    "    $fstrobe(fd, \"c\\\"\");\n"
                    "    #1;\n"
                    "    $fmonitor(fd, \"d\\b\");\n"
                    "    #1;\n"),
            "a\tbA\\\nB\nc\"\ndb\n");
}

}  // namespace
