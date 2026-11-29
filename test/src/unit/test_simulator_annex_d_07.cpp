#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_annex_d_call_forms.h"

using namespace delta;

namespace {

TEST(OptionalLogSim, LoggingEnabledByDefault) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial begin end\n"
      "endmodule\n",
      f);
  LowerAndRun(design, f);
  EXPECT_TRUE(f.ctx.LoggingEnabled());
}

TEST(OptionalLogSim, NologDisablesOutput) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial $nolog;\n"
      "endmodule\n",
      f);
  LowerAndRun(design, f);
  EXPECT_FALSE(f.ctx.LoggingEnabled());
}

TEST(OptionalLogSim, LogReenablesOutput) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial begin\n"
      "    $nolog;\n"
      "    $log;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerAndRun(design, f);
  EXPECT_TRUE(f.ctx.LoggingEnabled());
}

TEST(OptionalLogSim, BareLogLeavesNoFilenameByDefault) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  initial $log;\n"
      "endmodule\n",
      f);
  LowerAndRun(design, f);
  EXPECT_TRUE(f.ctx.LoggingEnabled());
  EXPECT_EQ(f.ctx.LogFile(), "");
}

constexpr const char* kLogForm =
    "$log is written as a task statement with no argument or with one string "
    "naming the log file, and this call is not";

constexpr const char* kNologForm =
    "$nolog is written as a task statement with no argument, and this call is "
    "not";

TEST(OptionalLogForm, DISABLED_NologWithAnArgumentIsReported) {
  ExpectOnlyTheMalformedCallReported("$nolog", "$nolog(\"x\")", kNologForm,
                                     "D.7");
}

TEST(OptionalLogForm, DISABLED_LogAndNologUsedAsFunctionsAreReported) {
  ExpectOnlyTheMalformedCallReported("$log", "v = $log", kLogForm, "D.7");
  ExpectOnlyTheMalformedCallReported("$nolog", "v = $nolog", kNologForm, "D.7");
}

}  // namespace
