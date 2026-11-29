#include <gtest/gtest.h>

#include <cstdio>
#include <string>

#include "fixture_simulator.h"
#include "helpers_temp_file.h"

using namespace delta;

namespace {

TEST(ClassGcSim, ObjectReadAgainByAnFmonitorSurvivesItsCaller) {
  const std::string kPath = ::testing::TempDir() + "class_gc_fmonitor.txt";
  SimFixture f;
  RunCapture(
      "class C; int x = 7; endclass\n"
      "module m;\n"
      "  C z;\n"
      "  int k;\n"
      "  int fd;\n"
      "  initial begin\n"
      "    automatic C c = new;\n"
      "    fd = $fopen(\"" +
          kPath +
          "\", \"w\");\n"
          "    $fmonitor(fd, \"%0d %0d\", c.x, k);\n"
          "  end\n"
          "  initial #10 k = 1;\n"
          "  initial repeat (5) begin #1 repeat (50) z = new; end\n"
          "  initial #20 $fclose(fd);\n"
          "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(SlurpFile(kPath), "7 0\n7 1\n");
  std::remove(kPath.c_str());
}

}  // namespace
