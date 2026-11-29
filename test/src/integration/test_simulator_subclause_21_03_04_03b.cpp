#include <gtest/gtest.h>

#include <cstdio>
#include <string>

#include "fixture_simulator.h"
#include "helpers_placeholder_paths.h"
#include "helpers_temp_file.h"

using namespace delta;

namespace {

TEST(ScanfDestinations, ClassPropertiesAndElementsTakeTheFields) {
  SimFixture f;
  std::string path = "/tmp/deltahdl_t21030403_props.txt";
  SeedFile(path, "12 world\n");
  std::string out = RunCapture(
      "module t;\n"
      "  class R;\n"
      "    string s; int n; string w; int k;\n"
      "    function void scan; void'($sscanf(\"41\", \"%d\", k)); endfunction\n"
      "  endclass\n"
      "  R r = new;\n"
      "  integer fd, c;\n"
      "  int arr[3];\n"
      "  initial begin\n"
      "    c = $sscanf(\"word\", \"%s\", r.s);\n"
      "    $display(\"%0d %s\", c, r.s);\n"
      "    fd = $fopen(\"" +
          path +
          "\", \"r\");\n"
          "    c = $fscanf(fd, \"%d %s\", r.n, r.w);\n"
          "    $display(\"%0d %0d %s\", c, r.n, r.w);\n"
          "    $fclose(fd);\n"
          "    r.scan();\n"
          "    $display(\"%0d\", r.k);\n"
          "    c = $sscanf(\"5\", \"%d\", arr[1]);\n"
          "    $display(\"%0d %0d\", c, arr[1]);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_EQ(out, "1 word\n2 12 world\n41\n1 5\n");
  std::remove(path.c_str());
}

struct ByteScan {
  std::string decl;
  std::string scan;
  std::string show;
};

std::string ScanBytes(const std::string& tag, const std::string& bytes,
                      const ByteScan& c, SimFixture& f) {
  SeedFile(PlaceholderPath("t2134403", tag, 0), bytes);
  std::string out =
      RunWithPlaceholderPaths("t2134403", tag,
                              "module t;\n" + c.decl +
                                  "\n"
                                  "  integer fd, n;\n"
                                  "  initial begin\n"
                                  "    fd = $fopen(\"<P0>\", \"rb\");\n"
                                  "    n = " +
                                  c.scan +
                                  ";\n"
                                  "    $display(\"%0d \", n, " +
                                  c.show +
                                  ");\n"
                                  "    $fclose(fd);\n"
                                  "  end\n"
                                  "endmodule\n",
                              f);
  RemovePlaceholderPaths("t2134403", tag);
  return out;
}

TEST(ScanfDestinations, UnformattedTwoValueReadsInNativeOrder) {
  SimFixture f;
  EXPECT_EQ(ScanBytes("u32", std::string("\x11\x22\x33\x44", 4),
                      {"  reg [31:0] v;", "$fscanf(fd, \"%u\", v)",
                       "v == 32'h44332211"},
                      f),
            "1 1\n");
}

TEST(ScanfDestinations, UnformattedFourValueReadsAvalThenBvalInNativeOrder) {
  SimFixture f;
  EXPECT_EQ(ScanBytes("z32", std::string("\x11\x22\x33\x44\x03\x00\x00\x00", 8),
                      {"  logic [31:0] v;", "$fscanf(fd, \"%z\", v)",
                       "v === 32'b0100_0100_0011_0011_0010_0010_0001_00zx"},
                      f),
            "1 1\n");
}

TEST(ScanfDestinations, UnformattedTwoValueFillsAWideTargetLowChunkFirst) {
  SimFixture f;
  EXPECT_EQ(ScanBytes("u72",
                      std::string("\x11\x22\x33\x44\x55\x66\x77\x88\x99\xaa"
                                  "\xbb\xcc",
                                  12),
                      {"  reg [71:0] v;", "$fscanf(fd, \"%u\", v)",
                       "v == 72'h99_88776655_44332211"},
                      f),
            "1 1\n");
}

TEST(ScanfDestinations, UnformattedFourValueFillsAWideTargetLowChunkFirst) {
  SimFixture f;
  std::string bytes;
  for (const char* chunk :
       {"\x11\x22\x33\x44", "\x55\x66\x77\x88", "\x99\xaa\xbb\xcc"}) {
    bytes += std::string(chunk, 4) + std::string(4, '\0');
  }
  EXPECT_EQ(ScanBytes("z72", bytes,
                      {"  logic [71:0] v;", "$fscanf(fd, \"%z\", v)",
                       "v === 72'h99_88776655_44332211"},
                      f),
            "1 1\n");
}

TEST(ScanfDestinations, UnformattedReadShortOfAWideTargetAssignsNoItem) {
  SimFixture f;
  std::string out =
      ScanBytes("short", std::string("\x11\x22\x33\x44\x55\x66\x77\x88", 8),
                {"  reg [71:0] v;", "$fscanf(fd, \"%u\", v)", "1'b1"}, f);
  EXPECT_NE(out.substr(0, 2), "1 ") << out;
}

TEST(ScanfDestinations, FscanfDoesNotTreatANulByteAsWhiteSpace) {
  SimFixture f;
  EXPECT_EQ(
      ScanBytes("nul",
                std::string("7\0"
                            "8",
                            3),
                {"  integer a = 0, b = 99;", "$fscanf(fd, \"%d %d\", a, b)",
                 "$sformatf(\"%0d %0d\", a, b)"},
                f),
      "1 7 99\n");
}

}  // namespace
