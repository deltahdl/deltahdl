#include <gtest/gtest.h>

#include <cmath>
#include <type_traits>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_in_process.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/svdpi.h"

namespace delta {
namespace {

TEST(TimeInADesign, TheTimeStructureIsThatOfVpi) {
  EXPECT_TRUE((std::is_same_v<svTimeVal, s_vpi_time>));
  EXPECT_EQ(sv_scaled_real_time, vpiScaledRealTime);
  EXPECT_EQ(sv_sim_time, vpiSimTime);
}

TEST(TimeInADesign, TheFunctionsHaveTheirPrototypes) {
  EXPECT_TRUE((std::is_same_v<decltype(svGetTime), int(svScope, svTimeVal*)>));
  EXPECT_TRUE((std::is_same_v<decltype(svGetTimeUnit), int(svScope, int*)>));
  EXPECT_TRUE(
      (std::is_same_v<decltype(svGetTimePrecision), int(svScope, int*)>));
}

std::vector<double> TimesReadIn(svScope scope) {
  svTimeVal scaled = {};
  scaled.type = sv_scaled_real_time;
  svTimeVal count = {};
  count.type = sv_sim_time;
  int unit = 99;
  int precision = 99;
  EXPECT_EQ(svGetTime(scope, &scaled), 0);
  EXPECT_EQ(svGetTime(scope, &count), 0);
  EXPECT_EQ(svGetTimeUnit(scope, &unit), 0);
  EXPECT_EQ(svGetTimePrecision(scope, &precision), 0);
  return {std::round(scaled.real * 1e9) / 1e9, static_cast<double>(unit),
          static_cast<double>(precision), static_cast<double>(count.high),
          static_cast<double>(count.low)};
}

TEST(TimeInADesign, EachDeclaringScopeAndNoScopeReadTheirOwnTimes) {
  SimFixture f;
  std::vector<std::vector<double>> seen;
  RunWithForeignFunctions(
      "timeunit 100ns/10ns;\n"
      "import \"DPI-C\" context see = function void see_unit();\n"
      "package p;\n"
      "  timeunit 1us/1ns;\n"
      "  import \"DPI-C\" context see = function void see_package();\n"
      "endpackage\n"
      "module top;\n"
      "  timeunit 1ns/1ps;\n"
      "  import \"DPI-C\" context see = function void see_module();\n"
      "  import \"DPI-C\" context function void see_none();\n"
      "  initial #2.5 begin\n"
      "    see_unit();\n"
      "    p::see_package();\n"
      "    see_module();\n"
      "    see_none();\n"
      "  end\n"
      "endmodule\n",
      f,
      {{"see",
        [&seen](std::vector<DpiArgValue>&) {
          seen.push_back(TimesReadIn(svGetScope()));
          return DpiArgValue::FromInt(0);
        }},
       {"see_none", [&seen](std::vector<DpiArgValue>&) {
          seen.push_back(TimesReadIn(nullptr));
          return DpiArgValue::FromInt(0);
        }}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(seen,
            (std::vector<std::vector<double>>{{0.025, -7, -8, 0, 2500},
                                              {0.0025, -6, -9, 0, 2500},
                                              {2.5, -9, -12, 0, 2500},
                                              {2500, -12, -12, 0, 2500}}));
}

}  // namespace
}  // namespace delta
