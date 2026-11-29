#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "helpers_dpi_c_binding.h"

using namespace delta;

namespace {

void WriteNineAndEleven(int* o, int* p) {
  *o = 9;
  *p = 11;
}

int32_t ProcessesWokenByWriteback(const char* watchers, const char* var) {
  return IntVariableAfterRun(
      std::string("module top;\n"
                  "  import \"DPI-C\" function void c_write2(output int o, "
                  "output int p);\n"
                  "  int o;\n"
                  "  int p;\n"
                  "  int seen_o = -1;\n"
                  "  int seen_both = -1;\n") +
          watchers +
          "  initial #1 c_write2(o, p);\n"
          "endmodule\n",
      {{"c_write2", reinterpret_cast<void*>(&WriteNineAndEleven)}},
      "subclause_35_06_02_wakeups", var);
}

TEST(DpiValueChangeInADesign,
     AProcessWaitingOnAnOutputActualWakesOnTheNewValue) {
  EXPECT_EQ(ProcessesWokenByWriteback("  initial @(o) seen_o = o;\n", "seen_o"),
            9);
}

TEST(DpiValueChangeInADesign,
     BothOutputActualsHoldTheirValuesOnceAWaiterWakes) {
  EXPECT_EQ(
      ProcessesWokenByWriteback(
          "  initial @(o or p) #0 seen_both = o * 100 + p;\n", "seen_both"),
      911);
}

}  // namespace
