#include <gtest/gtest.h>

#include <string>

#include "fixture_memory_files.h"
#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(FilePositioning, RewindReturnsMinusOneOnInvalidDescriptor) {
  SysTaskFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  integer r;\n"
      "  initial begin\n"
      "    r = $rewind(32'h0001_2345);\n"
      "    $display(\"r=%0d\", r);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("r=-1"), std::string::npos) << out;
}

TEST(FilePositioning, PositioningErrorCauseReportedThroughFerror) {
  SysTaskFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  integer p, e;\n"
      "  reg [639:0] msg;\n"
      "  initial begin\n"
      "    p = $ftell(32'h0001_2345);\n"
      "    e = $ferror(32'h0001_2345, msg);\n"
      "    $display(\"p=%0d nz=%0d has_msg=%0d\", p, e != 0, msg != 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_NE(out.find("p=-1 nz=1 has_msg=1"), std::string::npos) << out;
}

TEST(FilePositioning, FseekMovesFromTheStartTheCurrentPlaceAndTheEnd) {
  EXPECT_EQ(RunReading("0123456789", "  integer a, b, c, x, y, z;\n",
                       "    a = $fseek(fd, 4, 0); x = $fgetc(fd);\n"
                       "    b = $fseek(fd, 2, 1); y = $fgetc(fd);\n"
                       "    c = $fseek(fd, -1, 2); z = $fgetc(fd);\n"
                       "    $display(\"%0d %0d %0d\", a, b, c);\n"
                       "    $display(\"%c%c%c\", x, y, z);\n"),
            "0 0 0\n479\n");
}

TEST(FilePositioning, FtellGivesThePlaceOfTheNextByte) {
  EXPECT_EQ(RunReading("0123456789", "  integer c, start, read, moved;\n",
                       "    start = $ftell(fd);\n"
                       "    c = $fgetc(fd); c = $fgetc(fd); c = $fgetc(fd);\n"
                       "    read = $ftell(fd);\n"
                       "    c = $fseek(fd, 7, 0);\n"
                       "    moved = $ftell(fd);\n"
                       "    $display(\"%0d %0d %0d\", start, read, moved);\n"),
            "0 3 7\n");
}

TEST(FilePositioning, OnlyASignedOffsetMovesBackward) {
  const std::string kContent =
      std::string(200, 'a') + "X" + std::string(46, 'b') + "Ycd";
  EXPECT_EQ(RunReading(kContent,
                       "  bit [7:0] forward = 200;\n"
                       "  byte back = -3;\n"
                       "  integer a, b, x, y;\n",
                       "    a = $fseek(fd, forward, 0); x = $fgetc(fd);\n"
                       "    b = $fseek(fd, back, 2); y = $fgetc(fd);\n"
                       "    $display(\"%0d %c %0d %c\", a, x, b, y);\n"),
            "0 X 0 Y\n");
}

TEST(FilePositioning, RewindGoesToTheStartAndForgetsTheEnd) {
  EXPECT_EQ(
      RunReading("A", "  integer c, before, r, after;\n",
                 "    c = $fgetc(fd); c = $fgetc(fd);\n"
                 "    before = $feof(fd);\n"
                 "    r = $rewind(fd);\n"
                 "    after = $feof(fd);\n"
                 "    c = $fgetc(fd);\n"
                 "    $display(\"%0d %0d %0d %0d\", before != 0, r, after, "
                 "c);\n"),
      "1 0 0 65\n");
}

TEST(FilePositioning, AMoveCancelsThePushedCharacter) {
  EXPECT_EQ(RunReading("AB", "  integer c, x, y;\n",
                       "    c = $ungetc(\"Z\", fd);\n"
                       "    c = $rewind(fd); x = $fgetc(fd);\n"
                       "    c = $ungetc(\"Z\", fd);\n"
                       "    c = $fseek(fd, 1, 0); y = $fgetc(fd);\n"
                       "    $display(\"%c%c\", x, y);\n"),
            "AB\n");
}

TEST(FilePositioning, AnUnknownOperationAndAPlaceBeforeTheStartFail) {
  EXPECT_EQ(
      RunReading("0123456789",
                 "  integer c, a, why_a, b, why_b, place;\n  string s;\n",
                 "    c = $fseek(fd, 5, 0);\n"
                 "    a = $fseek(fd, 0, 3); why_a = $ferror(fd, s);\n"
                 "    b = $fseek(fd, -6, 1); why_b = $ferror(fd, s);\n"
                 "    place = $ftell(fd);\n"
                 "    $display(\"%0d %0d %0d %0d %0d\", a, why_a != 0, b, "
                 "why_b != 0, place);\n"),
      "-1 1 -1 1 5\n");
}

TEST(FilePositioning, AFileThatHasNoPlaceGivesMinusOneAndACause) {
  MemoryFiles files;
  files.Writes(0x80000003);
  EXPECT_EQ(RunCapture("module t;\n"
                       "  integer fd = 32'h8000_0003;\n"
                       "  integer a, why_a, b, why_b;\n"
                       "  string s;\n"
                       "  initial begin\n"
                       "    a = $ftell(fd); why_a = $ferror(fd, s);\n"
                       "    b = $rewind(fd); why_b = $ferror(fd, s);\n"
                       "    $display(\"%0d %0d %0d %0d\", a, why_a != 0, b, "
                       "why_b != 0);\n"
                       "  end\n"
                       "endmodule\n",
                       files.f),
            "-1 1 -1 1\n");
}

}  // namespace
