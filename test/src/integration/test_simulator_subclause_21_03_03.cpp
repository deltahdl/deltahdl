#include <gtest/gtest.h>

#include <cstdio>
#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(StringFormatTaskSim, RawSpecifiersCarryTheBytesFwriteWrites) {
  SimFixture f;
  const std::string kPath = "/tmp/deltahdl_t210303_raw.bin";
  std::string out = RunCapture(
      "module t;\n"
      "  logic [31:0] su, fu;\n"
      "  logic [63:0] sz, fz;\n"
      "  logic [7:0] w = 8'ha5;\n"
      "  logic [3:0] z = 4'bz1x0;\n"
      "  integer fd, n;\n"
      "  initial begin\n"
      "    $sformat(su, \"%u\", w);\n"
      "    $sformat(sz, \"%z\", z);\n"
      "    fd = $fopen(\"" +
          kPath +
          "\", \"wb\");\n"
          "    $fwrite(fd, \"%u\", w);\n"
          "    $fwrite(fd, \"%z\", z);\n"
          "    $fclose(fd);\n"
          "    fd = $fopen(\"" +
          kPath +
          "\", \"rb\");\n"
          "    n = $fread(fu, fd);\n"
          "    n = $fread(fz, fd);\n"
          "    $fclose(fd);\n"
          "    $display(\"%0d %0d\", su === fu, sz === fz);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1\n");
  std::remove(kPath.c_str());
}

}  // namespace
