#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_include_test_dir.h"
#include "helpers_preprocess_and_get.h"

static std::string RunTimescaled(const std::string& src) {
  SimFixture f;
  return PreprocessAndCapture(src, f);
}

TEST(TimescaleSimulation, ADirectiveInAnIncludedFileGovernsTheNextElement) {
  IncludeTestDir tmp;
  auto inc = tmp.WriteFile("ts.svh", "`timescale 1us / 1ns\n");
  auto out =
      RunTimescaled("`include \"" + inc.string() +
                    "\"\n"
                    "module t;\n  initial $printtimescale;\nendmodule\n");
  EXPECT_EQ(out, "Time scale of (t) is 1us / 1ns\n");
}
