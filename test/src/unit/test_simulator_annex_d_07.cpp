#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_annex_d_call_forms.h"

using namespace delta;

namespace {

TEST(OptionalLogSim, ABareLogWithNoFileOpenIsAccepted) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  initial begin\n"
      "    $log;\n"
      "    $display(\"still printed\");\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(out, "still printed\n");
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
