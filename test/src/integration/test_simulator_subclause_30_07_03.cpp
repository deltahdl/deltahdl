#include <gtest/gtest.h>

#include <string>

#include "helpers_annotated_pulse_run.h"
#include "helpers_temp_file.h"

using namespace delta;

namespace {

std::string WriteSdf(const std::string& stem, const std::string& entry) {
  const std::string kPath = "/tmp/delta_c30_07_03_" + stem + ".sdf";
  SeedFile(kPath,
           "(DELAYFILE (CELL (CELLTYPE \"drive\") (INSTANCE top/c) "
           "(DELAY (ABSOLUTE " +
               entry + "))))\n");
  return kPath;
}

TEST(SdfPulseLimitRun, SdfLimitsLetThePulseThroughDespiteSpecparam) {
  EXPECT_EQ(
      RunAnnotatedPulse(HalfPercent(), "    specparam PATHPULSE$a$y = (5);\n",
                        WriteSdf("loose", "(PATHPULSE a y (3))")),
      "t=7 y=1\nt=17 y=0\nt=21 y=1\n");
}

TEST(SdfPulseLimitRun, SdfLimitsRejectThePulseTheOptionsWouldPass) {
  EXPECT_EQ(RunAnnotatedPulse(HalfPercent(), "",
                              WriteSdf("tight", "(PATHPULSE a y (5))")),
            "t=7 y=1\n");
}

TEST(SdfPulseLimitRun, SdfPercentLimitsRejectThePulseTheOptionsWouldPass) {
  EXPECT_EQ(
      RunAnnotatedPulse(HalfPercent(), "",
                        WriteSdf("percent", "(PATHPULSEPERCENT a y (75))")),
      "t=7 y=1\n");
}

TEST(SdfPulseLimitRun, SdfErrorLimitFiltersThePulseToX) {
  EXPECT_EQ(
      RunAnnotatedPulse(HalfPercent(), "    specparam PATHPULSE$a$y = (5);\n",
                        WriteSdf("split", "(PATHPULSE a y (2) (6))")),
      "t=7 y=1\nt=17 y=x\nt=21 y=1\n");
}

}  // namespace
