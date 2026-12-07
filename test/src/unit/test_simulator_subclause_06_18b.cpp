#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kArrayTypedefs =
    "  typedef int fix_t [5];\n"
    "  typedef int dyn_t [];\n"
    "  typedef int que_t [$];\n"
    "  typedef int map_t [string];\n"
    "  fix_t v;\n"
    "  fix_t g = '{1, 2, 3, 4, 5};\n"
    "  dyn_t d;\n"
    "  que_t c;\n"
    "  map_t m;\n";

constexpr std::string_view kFill =
    "  function automatic void fill();\n"
    "    v[2] = 3;\n"
    "    d = new[3];\n"
    "    d[1] = 6;\n"
    "    c.push_back(5);\n"
    "    m[\"k\"] = 4;\n"
    "  endfunction\n";

constexpr std::string_view kArraysPrinted = "3 5 4 3 6 1 5 1 4\n";

std::string ArrayReads(std::string_view prefix) {
  return std::format(
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", {0}v[2],\n"
      "        $size({0}v), {0}g[3], $size({0}d), {0}d[1], {0}c.size(),\n"
      "        {0}c[0], {0}m.num(), {0}m[\"k\"]);\n",
      prefix);
}

std::string ModuleCallingFill(std::string_view import, std::string_view call,
                              std::string_view reads) {
  return std::format(
      "module t;\n{}  initial begin\n    {}();\n{}  end\nendmodule\n", import,
      call, reads);
}

TEST(ScopeArrayTypedefSim, APackagesOwnVariableTakesItsTypedefsDimensions) {
  const std::string kPackage =
      std::format("package q;\n{}{}endpackage\n", kArrayTypedefs, kFill);
  const std::string kModules[] = {
      ModuleCallingFill("", "q::fill", ArrayReads("q::")),
      ModuleCallingFill("  import q::*;\n", "fill", ArrayReads("")),
      ModuleCallingFill("  import q::v, q::g, q::d, q::c, q::m, q::fill;\n",
                        "fill", ArrayReads("")),
  };
  for (const std::string& mod : kModules) {
    SimFixture f;
    EXPECT_EQ(RunCapture(kPackage + mod, f), kArraysPrinted) << mod;
    EXPECT_FALSE(f.has_errors) << mod;
  }
}

TEST(ScopeArrayTypedefSim, AUnitsOwnVariableTakesItsTypedefsDimensions) {
  const std::string kSrc = std::format(
      "{}{}{}", kArrayTypedefs, kFill,
      ModuleCallingFill("", "fill", ArrayReads("") + ArrayReads("$unit::")));
  SimFixture f;
  EXPECT_EQ(RunCapture(kSrc, f), std::format("{0}{0}", kArraysPrinted));
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
