#include <gtest/gtest.h>

#include <string>

#include "fixture_memory_files.h"
#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ReadCharacterFromMemory, FgetcGivesEachByteAndThenEof) {
  EXPECT_EQ(RunReading("A\xFF", "  integer a, b, c;\n",
                       "    a = $fgetc(fd);\n"
                       "    b = $fgetc(fd);\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %0d %0d\", a, b, c);\n"),
            "65 255 -1\n");
}

TEST(ReadCharacterFromMemory, APushedCharacterComesBeforeTheNextByte) {
  EXPECT_EQ(RunReading("AB", "  integer code, a, b, c;\n",
                       "    a = $fgetc(fd);\n"
                       "    code = $ungetc(\"Z\", fd);\n"
                       "    b = $fgetc(fd);\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %0d %0d %0d\", code, a, b, c);\n"),
            "0 65 90 66\n");
}

TEST(ReadCharacterFromMemory, PushingEofFailsAndLeavesTheInput) {
  EXPECT_EQ(RunReading("PQ", "  integer code, err, c;\n  string why;\n",
                       "    code = $ungetc(-1, fd);\n"
                       "    err = $ferror(fd, why);\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %0d %0d %0d\", code, err != 0, "
                       "why.len() > 0, c);\n"),
            "-1 1 1 80\n");
}

TEST(ReadCharacterFromMemory, AWriteOnlyDescriptorGivesBackWhatWasPushed) {
  MemoryFiles files;
  files.Writes(0x80000003);
  EXPECT_EQ(RunCapture("module t;\n"
                       "  integer fd = 32'h8000_0003;\n"
                       "  integer code, a, b, refused, c;\n"
                       "  initial begin\n"
                       "    code = $ungetc(\"Q\", fd);\n"
                       "    a = $fgetc(fd);\n"
                       "    b = $fgetc(fd);\n"
                       "    refused = $ungetc(-1, fd);\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", code, a, b, "
                       "refused, c);\n"
                       "  end\n"
                       "endmodule\n",
                       files.f),
            "0 81 -1 -1 -1\n");
}

TEST(ReadCharacterFromMemory, ADescriptorThatIsNotOpenTakesAndGivesNothing) {
  EXPECT_EQ(
      RunReading("A", "  integer code, first, c, second;\n  string why;\n",
                 "    code = $ungetc(\"Q\", 32'h8000_0009);\n"
                 "    first = $ferror(32'h8000_0009, why);\n"
                 "    c = $fgetc(32'h8000_0009);\n"
                 "    second = $ferror(32'h8000_0009, why);\n"
                 "    $display(\"%0d %0d %0d %0d\", code, first != 0, c, "
                 "second != 0);\n"),
      "-1 1 -1 1\n");
}

}  // namespace
