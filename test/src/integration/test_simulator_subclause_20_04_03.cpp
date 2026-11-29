#include <gtest/gtest.h>

#include <cstdio>
#include <string>

#include "fixture_simulator.h"
#include "helpers_preprocess_and_get.h"
#include "helpers_temp_file.h"

using namespace delta;

namespace {

TEST(TimeformatSysTask, FileOutputTaskAppliesFormat) {
  SimFixture f;
  const std::string kPath = "/tmp/deltahdl_tf_20_04_03_file.txt";
  std::remove(kPath.c_str());
  RunCapture(
      "module t;\n"
      "  integer fd;\n"
      "  initial begin\n"
      "    $timeformat(-9, 2, \" ns\", 0);\n"
      "    fd = $fopen(\"" +
          kPath +
          "\", \"w\");\n"
          "    $fdisplay(fd, \"%t\", 5);\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_EQ(SlurpFile(kPath), "5.00 ns\n");
  std::remove(kPath.c_str());
}

TEST(TimeformatSysTask, FileWriteStrobeAndMonitorApplyTheFormat) {
  SimFixture f;
  const std::string kPath = "/tmp/deltahdl_tf_20_04_03_tasks.txt";
  std::remove(kPath.c_str());
  PreprocessAndCapture(
      "`timescale 1ns / 1ps\n"
      "module t;\n"
      "  integer fd;\n"
      "  initial begin\n"
      "    $timeformat(-9, 1, \"n\", 6);\n"
      "    fd = $fopen(\"" +
          kPath +
          "\", \"w\");\n"
          "    $fwrite(fd, \"w[%t]\\n\", 6ns);\n"
          "    $fstrobe(fd, \"s[%t]\", 7ns);\n"
          "    #1 $fmonitor(fd, \"m[%t]\", $realtime);\n"
          "    #1 $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_EQ(SlurpFile(kPath), "w[  6.0n]\ns[  7.0n]\nm[  1.0n]\n");
  std::remove(kPath.c_str());
}

}  // namespace
