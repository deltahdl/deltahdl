#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_memory_files.h"
#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(FreadFromMemoryFile, AVariableTakesTheFirstByteInItsHighestPlace) {
  EXPECT_EQ(RunReading("\xAA\xBB\xFF\x01\xCC",
                       "  integer a, b, c, d;\n  bit [15:0] v, w;\n"
                       "  bit [8:0] n;\n  bit [7:0] x;\n",
                       "    a = $fread(v, fd);\n"
                       "    b = $fread(n, fd);\n"
                       "    c = $fread(w, fd);\n"
                       "    d = $fread(x, fd);\n"
                       "    $display(\"%0d %0d %0d %0d\", a, b, c, d);\n"
                       "    $display(\"%h %h %h\", v, n, w);\n"),
            "2 2 1 0\naabb 101 cc00\n");
}

TEST(FreadFromMemoryFile, AnUnpackedStructureIsReadMemberByMember) {
  EXPECT_EQ(
      RunReading("\x01\x02\x03\x81\x44\x55",
                 "  typedef struct {bit [8:0] a; bit [7:0] b;} pair_t;\n"
                 "  typedef struct packed {bit [3:0] h; bit [3:0] l;} "
                 "packed_t;\n"
                 "  pair_t whole, cut;\n  packed_t p;\n  integer m, n, k;\n",
                 "    m = $fread(whole, fd);\n"
                 "    k = $fread(p, fd);\n"
                 "    n = $fread(cut, fd);\n"
                 "    $display(\"%0d %h %h\", m, whole.a, whole.b);\n"
                 "    $display(\"%0d %h %h\", k, p.h, p.l);\n"
                 "    $display(\"%0d %h\", n, cut.a);\n"),
      "3 102 03\n1 8 1\n2 055\n");
}

TEST(FreadFromMemoryFile, AnUnpackedUnionIsReadByItsFirstMember) {
  EXPECT_EQ(RunReading("\x5A\x66",
                       "  union {bit [7:0] a; bit [15:0] w;} u;\n"
                       "  integer n, c;\n",
                       "    n = $fread(u, fd);\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %h %h\", n, u.a, c[7:0]);\n"),
            "1 5a 66\n");
}

constexpr std::string_view kFourWords =
    "  bit [7:0] m [0:3] = '{8'hF0, 8'hF1, 8'hF2, 8'hF3};\n  integer n, c;\n";

constexpr std::string_view kShowFourWords =
    "    c = $fgetc(fd);\n"
    "    $display(\"%0d %h %h %h %h %0d\", n, m[0], m[1], m[2], m[3], c);\n";

std::string LoadFourWords(const std::string& call) {
  return RunReading("\x11\x22\x33\x44\x55", std::string(kFourWords),
                    "    n = " + call + ";\n" + std::string(kShowFourWords));
}

TEST(FreadFromMemoryFile, AMemoryIsFilledFromItsLowestAddress) {
  EXPECT_EQ(LoadFourWords("$fread(m, fd)"), "4 11 22 33 44 85\n");
}

TEST(FreadFromMemoryFile, AStartIsTheAddressOfTheFirstWordLoaded) {
  EXPECT_EQ(LoadFourWords("$fread(m, fd, 2)"), "2 f0 f1 11 22 51\n");
}

TEST(FreadFromMemoryFile, ACountLimitsTheWordsWithAndWithoutAStart) {
  EXPECT_EQ(LoadFourWords("$fread(m, fd, 1, 2)"), "2 f0 11 22 f3 51\n");
  EXPECT_EQ(LoadFourWords("$fread(m, fd, , 1)"), "1 11 f1 f2 f3 34\n");
}

TEST(FreadFromMemoryFile, WordsPastTheDataKeepWhatTheyHeld) {
  EXPECT_EQ(RunReading("\x11\x22\x33",
                       "  bit [15:0] m [3:0] = '{4{16'hEEEE}};\n  integer n;\n",
                       "    n = $fread(m, fd);\n"
                       "    $display(\"%0d %h %h %h %h\", n, m[0], m[1], m[2], "
                       "m[3]);\n"),
            "3 1122 3300 eeee eeee\n");
}

std::string LoadAcrossZero(const std::string& range, const std::string& call) {
  return RunReading("\x11\x22\x33\x44\x55",
                    "  bit [7:0] m " + range +
                        " = '{4{8'hEE}};\n"
                        "  integer n;\n",
                    "    n = " + call +
                        ";\n"
                        "    $display(\"%0d %h %h %h %h\", n, m[-2], m[-1], "
                        "m[0], m[1]);\n");
}

TEST(FreadFromMemoryFile, AMemoryWithANegativeBoundIsFilledFromIt) {
  EXPECT_EQ(LoadAcrossZero("[-2:1]", "$fread(m, fd)"), "4 11 22 33 44\n");
  EXPECT_EQ(LoadAcrossZero("[1:-2]", "$fread(m, fd)"), "4 11 22 33 44\n");
}

TEST(FreadFromMemoryFile, ANegativeStartIsAnAddressOfSuchAMemory) {
  EXPECT_EQ(LoadAcrossZero("[-2:1]", "$fread(m, fd, -1)"), "3 ee 11 22 33\n");
  EXPECT_EQ(LoadAcrossZero("[-2:1]", "$fread(m, fd, -1, 2)"),
            "2 ee 11 22 ee\n");
  EXPECT_EQ(LoadAcrossZero("[-2:1]", "$fread(m, fd, , 3)"), "3 11 22 33 ee\n");
}

TEST(FreadFromMemoryFile, AMemoryBelowZeroIsFilled) {
  EXPECT_EQ(
      RunReading("\x11\x22\x33", "  bit [7:0] m [-4:-3];\n  integer n, c;\n",
                 "    n = $fread(m, fd);\n"
                 "    c = $fgetc(fd);\n"
                 "    $display(\"%0d %h %h %0d\", n, m[-4], m[-3], c);\n"),
      "2 11 22 51\n");
}

constexpr std::string_view kHolder =
    "  class Holder;\n"
    "    bit [7:0] m [0:2];\n"
    "    bit [15:0] w;\n"
    "    static bit [15:0] sw;\n"
    "    static bit [7:0] sm [0:1];\n"
    "    function int word(integer fd); return $fread(w, fd); endfunction\n"
    "    function int all(integer fd); return $fread(m, fd); endfunction\n"
    "    function int from(integer fd, int at);\n"
    "      return $fread(m, fd, at);\n"
    "    endfunction\n"
    "  endclass\n"
    "  Holder h = new;\n"
    "  integer a, b;\n";

TEST(FreadFromMemoryFile, PropertiesAreLoadedInAMethod) {
  EXPECT_EQ(RunReading("\x11\x22\x33\x44\x55\x66", std::string(kHolder),
                       "    a = h.word(fd);\n"
                       "    b = h.all(fd);\n"
                       "    $display(\"%0d %h %0d %h %h %h\", a, h.w, b, "
                       "h.m[0], h.m[1], h.m[2]);\n"),
            "2 1122 3 33 44 55\n");
  EXPECT_EQ(RunReading("\x11\x22\x33", std::string(kHolder),
                       "    a = h.from(fd, 1);\n"
                       "    $display(\"%0d %h %h %h\", a, h.m[0], h.m[1], "
                       "h.m[2]);\n"),
            "2 00 11 22\n");
}

TEST(FreadFromMemoryFile, PropertiesAreLoadedThroughAHandle) {
  EXPECT_EQ(RunReading("\x11\x22\x33\x44\x55\x66", std::string(kHolder),
                       "    a = $fread(h.w, fd);\n"
                       "    b = $fread(h.m, fd, 1);\n"
                       "    $display(\"%0d %h %0d %h %h %h\", a, h.w, b, "
                       "h.m[0], h.m[1], h.m[2]);\n"),
            "2 1122 2 00 33 44\n");
}

TEST(FreadFromMemoryFile, StaticPropertiesAreLoadedThroughTheClass) {
  EXPECT_EQ(RunReading("\x11\x22\x33\x44\x55", std::string(kHolder),
                       "    a = $fread(Holder::sw, fd);\n"
                       "    b = $fread(Holder::sm, fd);\n"
                       "    $display(\"%0d %h %0d %h %h\", a, Holder::sw, b, "
                       "Holder::sm[0], Holder::sm[1]);\n"),
            "2 1122 2 33 44\n");
}

TEST(FreadFromMemoryFile, AnElementAMemberAndAPartSelectAreLoaded) {
  EXPECT_EQ(RunReading("\x11\x22\x33\x44\x55",
                       "  bit [7:0] m [0:1];\n"
                       "  struct {bit [7:0] k; bit [15:0] w;} s;\n"
                       "  bit [23:0] v;\n"
                       "  integer a, b, c;\n",
                       "    a = $fread(m[1], fd);\n"
                       "    b = $fread(s.w, fd);\n"
                       "    c = $fread(v[15:8], fd);\n"
                       "    $display(\"%0d %0d %0d\", a, b, c);\n"
                       "    $display(\"%h %h %h %h %h\", m[0], m[1], s.k, s.w, "
                       "v);\n"),
            "1 2 1\n00 11 00 2233 004400\n");
}

TEST(FreadFromMemoryFile, AnotherInstancesVariableAndMemoryAreLoaded) {
  MemoryFiles files;
  files.Reads(0x80000003, "\x11\x22\x33\x44\x55");
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  bit [7:0] m [0:1];\n"
                       "  bit [15:0] v;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  leaf u1();\n"
                       "  integer fd = 32'h8000_0003;\n"
                       "  integer a, b;\n"
                       "  initial begin\n"
                       "    a = $fread(u1.v, fd);\n"
                       "    b = $fread(u1.m, fd);\n"
                       "    $display(\"%0d %h %0d %h %h\", a, u1.v, b, "
                       "u1.m[0], u1.m[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       files.f),
            "2 1122 2 33 44\n");
}

TEST(FreadFromMemoryFile, ADescriptorNotOpenForReadingGivesZeroAndACause) {
  MemoryFiles files;
  files.Writes(0x80000003);
  EXPECT_EQ(RunCapture("module t;\n"
                       "  integer n, err;\n"
                       "  bit [7:0] v = 8'h7E;\n"
                       "  string why;\n"
                       "  initial begin\n"
                       "    n = $fread(v, 32'h8000_0003);\n"
                       "    err = $ferror(32'h8000_0003, why);\n"
                       "    $display(\"%0d %h %0d %0d\", n, v, err != 0, "
                       "why.len() > 0);\n"
                       "  end\n"
                       "endmodule\n",
                       files.f),
            "0 7e 1 1\n");
}

}  // namespace
