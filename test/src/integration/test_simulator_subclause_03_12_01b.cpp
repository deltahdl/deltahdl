#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "helpers_lowered_compilation_units.h"
#include "simulator/dpi_binding.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

int SeparateUnitsAddOne(int x) { return x + 1; }
int SeparateUnitsAddTwo(int x) { return x + 2; }
int SeparateUnitsAddThree(int x) { return x + 3; }

TEST(SeparateUnitsSim, EachUnitsDpiImportIsItsOwn) {
  SimFixture f;
  auto* design = LowerUnits(
      {"import \"DPI-C\" add_one = function int f(input int x);\n"
       "module top;\n"
       "  int a;\n"
       "  child c();\n"
       "  initial a = f(10);\n"
       "endmodule\n",
       "import \"DPI-C\" add_two = function int f(input int x);\n"
       "module child;\n"
       "  import \"DPI-C\" add_three = function int h(input int x);\n"
       "  int b, bh;\n"
       "  initial begin b = f(10); bh = h(10); end\n"
       "endmodule\n"},
      f);
  ASSERT_NE(design, nullptr);
  ASSERT_NE(f.ctx.GetDpiRuntime(), nullptr);
  const auto* second = f.ctx.GetDpiRuntime()->FindImportIn("$unit#1", "f");
  ASSERT_NE(second, nullptr);
  EXPECT_EQ(second->c_name, "add_two");
  EXPECT_EQ(f.ctx.Units().UnitOf("c."), 1);
  BindDpiImports(
      *f.ctx.GetDpiRuntime(),
      LookupIn(
          {{"add_one", reinterpret_cast<void*>(&SeparateUnitsAddOne)},
           {"add_two", reinterpret_cast<void*>(&SeparateUnitsAddTwo)},
           {"add_three", reinterpret_cast<void*>(&SeparateUnitsAddThree)}}),
      CallBuildDir("separate_units_dpi"), "cc", f.diag);
  f.scheduler.Run();
  EXPECT_EQ(ValueOf(f, "a"), 11u);
  EXPECT_EQ(ValueOf(f, "c.b"), 12u);
  EXPECT_EQ(ValueOf(f, "c.bh"), 13u);
}

}  // namespace
