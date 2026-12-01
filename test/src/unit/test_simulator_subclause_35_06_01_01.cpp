#include <gtest/gtest.h>

#include "helpers_dpi_take_int.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

TEST(DpiWysiwygOpenArray, NonOpenFormalSeenAsDeclaredType) {
  DpiRuntime rt;
  DpiArgValue result =
      CallTakeIntReportingFormal(rt, DpiArgValue::FromLongint(0x100000007));

  EXPECT_EQ(result.AsInt(), 7);
}

}  // namespace
