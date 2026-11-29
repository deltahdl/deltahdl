#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/sim_context.h"

using namespace delta;

namespace {

int cube_calls = 0;
int Cube(int a) {
  ++cube_calls;
  return a * a * a;
}

TEST(PureDpiCallRemoval, APureImportBoundToCIsEnteredOncePerInputValue) {
  cube_calls = 0;
  SimFixture f;
  RunWithImportsBound(
      "module t;\n"
      "  import \"DPI-C\" pure function int cube(input int a);\n"
      "  int r;\n"
      "  int s;\n"
      "  int u;\n"
      "  initial begin\n"
      "    r = cube(3);\n"
      "    s = cube(4);\n"
      "    u = cube(3);\n"
      "  end\n"
      "endmodule\n",
      f, {{"cube", reinterpret_cast<void*>(&Cube)}}, "subclause_35_05_02_pure");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  auto* r = f.ctx.FindVariable("r");
  auto* s = f.ctx.FindVariable("s");
  auto* u = f.ctx.FindVariable("u");
  ASSERT_NE(r, nullptr);
  ASSERT_NE(s, nullptr);
  ASSERT_NE(u, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 27U);
  EXPECT_EQ(s->value.ToUint64(), 64U);
  EXPECT_EQ(u->value.ToUint64(), 27U);
  EXPECT_EQ(cube_calls, 2);
}

}  // namespace
