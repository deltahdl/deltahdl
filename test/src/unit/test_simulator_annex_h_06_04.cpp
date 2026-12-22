#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_in_process.h"
#include "simulator/dpi_arg_value.h"

using namespace delta;

namespace {

TEST(DpiValueChanges, AChangeIsHandledAfterControlReturns) {
  SimFixture f;
  uint64_t held_while_running = 0;
  uint64_t woken_while_running = 0;
  RunWithForeignFunctions(
      "module t;\n"
      "  import \"DPI-C\" function void set(output int o, input int i);\n"
      "  int a = 7, b = 3, woken;\n"
      "  always @(a or b) woken++;\n"
      "  initial #1 set(a, b);\n"
      "endmodule\n",
      f, {{"set", [&](std::vector<DpiArgValue>& args) {
             args[0] = DpiArgValue::FromInt(42);
             args[1] = DpiArgValue::FromInt(-1);
             held_while_running = f.ctx.FindVariable("a")->value.ToUint64();
             woken_while_running =
                 f.ctx.FindVariable("woken")->value.ToUint64();
             return DpiArgValue::FromInt(0);
           }}});

  EXPECT_EQ(held_while_running, 7U);
  EXPECT_EQ(woken_while_running, 0U);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 42U);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 3U);
  EXPECT_EQ(f.ctx.FindVariable("woken")->value.ToUint64(), 1U);
}

}  // namespace
