#include <gtest/gtest.h>

#include <cstdio>
#include <fstream>
#include <ios>
#include <iterator>
#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string UnformattedBytes(const std::string& tag, const std::string& decl,
                             const std::string& init, const std::string& fmt) {
  SimFixture f;
  std::string path = "/tmp/deltahdl_t21020101b_" + tag + ".bin";
  RunCapture("module t;\n" + decl +
                 "  integer fd;\n"
                 "  initial begin\n" +
                 init + "    fd = $fopen(\"" + path +
                 "\", \"wb\");\n"
                 "    $fwrite(fd, \"" +
                 fmt +
                 "\", v);\n"
                 "    $fclose(fd);\n"
                 "  end\n"
                 "endmodule\n",
             f);
  std::ifstream ifs(path, std::ios::binary);
  std::string bytes((std::istreambuf_iterator<char>(ifs)),
                    std::istreambuf_iterator<char>());
  std::remove(path.c_str());
  return bytes;
}

TEST(UnpackedAggregateFormat, UnformattedStructIsWrittenMemberByMember) {
  std::string bytes = UnformattedBytes(
      "struct", "  typedef struct {int a; byte b;} s_t;\n  s_t v;\n",
      "    v.a = 1; v.b = 2;\n", "%u");
  EXPECT_EQ(bytes, std::string("\x01\0\0\0\x02\0\0\0", 8));
}

TEST(UnpackedAggregateFormat, UnformattedUnionIsWrittenAsItsFirstMember) {
  std::string bytes = UnformattedBytes(
      "union", "  typedef union {byte b; int a;} u_t;\n  u_t v;\n",
      "    v.a = 32'h11223344;\n", "%z");
  EXPECT_EQ(bytes, std::string("\x44\0\0\0\0\0\0\0", 8));
}

TEST(UnpackedAggregateFormat, UnformattedWiderThan32BitsWritesTheLowUnitFirst) {
  std::string bytes = UnformattedBytes(
      "u64", "  logic [63:0] v;\n", "    v = 64'h11223344_55667788;\n", "%u");
  EXPECT_EQ(bytes, std::string("\x88\x77\x66\x55\x44\x33\x22\x11", 8));
}

TEST(UnpackedAggregateFormat,
     FourValueWiderThan32BitsWritesEachUnitsPairLowFirst) {
  std::string bytes = UnformattedBytes(
      "z64", "  logic [63:0] v;\n", "    v = 64'h1122334x_5566778z;\n", "%z");
  EXPECT_EQ(bytes, std::string("\x80\x77\x66\x55\x0f\0\0\0"
                               "\x4f\x33\x22\x11\x0f\0\0\0",
                               16));
}

TEST(UnpackedAggregateFormat, TwoValueUnionIsWrittenAsItsFirstMember) {
  std::string bytes = UnformattedBytes(
      "u_union", "  typedef union {byte b; int a;} u_t;\n  u_t v;\n",
      "    v.a = 32'h11223344;\n", "%u");
  EXPECT_EQ(bytes, std::string("\x44\0\0\0", 4));
}

TEST(UnpackedAggregateFormat, FourValueStructIsWrittenMemberByMember) {
  std::string bytes = UnformattedBytes(
      "z_struct", "  typedef struct {int a; byte b;} s_t;\n  s_t v;\n",
      "    v.a = 1; v.b = 2;\n", "%z");
  EXPECT_EQ(bytes, std::string("\x01\0\0\0\0\0\0\0\x02\0\0\0\0\0\0\0", 16));
}

TEST(UnpackedAggregateFormat,
     DISABLED_AnUnformattedReadFillingAStructCountsOneItem) {
  SimFixture f;
  std::string path =
      "/tmp/"
      "deltahdl_t21020101b_AnUnformattedReadFillingAStructCountsOneItem.bin";
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} s_t;\n"
                       "  s_t r;\n"
                       "  integer fd, n;\n"
                       "  initial begin\n"
                       "    fd = $fopen(\"" +
                           path +
                           "\", \"wb\");\n"
                           "    $fwrite(fd, \"%u%u\", 32'd1, 32'd2);\n"
                           "    $fclose(fd);\n"
                           "    fd = $fopen(\"" +
                           path +
                           "\", \"rb\");\n"
                           "    n = $fscanf(fd, \"%u\", r);\n"
                           "    $display(\"%0d\", n);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "1\n");
  std::remove(path.c_str());
}

TEST(UnpackedAggregateFormat, AnUnformattedReadShortOfAStructCountsNoItem) {
  SimFixture f;
  std::string path =
      "/tmp/"
      "deltahdl_t21020101b_AnUnformattedReadShortOfAStructCountsNoItem.bin";
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} s_t;\n"
                       "  s_t r;\n"
                       "  integer fd, n;\n"
                       "  initial begin\n"
                       "    fd = $fopen(\"" +
                           path +
                           "\", \"wb\");\n"
                           "    $fwrite(fd, \"%u\", 32'd1);\n"
                           "    $fclose(fd);\n"
                           "    fd = $fopen(\"" +
                           path +
                           "\", \"rb\");\n"
                           "    n = $fscanf(fd, \"%u\", r);\n"
                           "    $display(\"%0d\", n);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "0\n");
  std::remove(path.c_str());
}

}  // namespace
