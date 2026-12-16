#include <gtest/gtest.h>

#include <functional>

#include "helpers_assertion_run.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

using namespace delta;

namespace {

constexpr const char* kDeferredFailing =
    "module top;\n"
    "  logic x = 0;\n"
    "  int failed1 = 0, failed2 = 0;\n"
    "  function void fail1(); failed1++; endfunction\n"
    "  function void fail2(); failed2++; endfunction\n"
    "  initial begin\n"
    "    a1: assert #0 (x) else fail1();\n"
    "    a2: assert #0 (x) else fail2();\n"
    "    $arm;\n"
    "  end\n"
    "endmodule\n";

std::function<void()> Control(int operation, const char* full_name) {
  return [operation, full_name] {
    vpiHandle target = full_name == nullptr
                           ? nullptr
                           : vpi_handle_by_name(VpiText(full_name), nullptr);
    EXPECT_EQ(vpi_control(operation, target), 1);
  };
}

TEST_F(AssertionRun, ResetFlushesADeferredAssertionsQueuedReport) {
  ArmInTurn({Control(vpiAssertionReset, "top.a1")});
  Run(kDeferredFailing);

  EXPECT_EQ(IntOf("top.failed1"), 0);
  EXPECT_EQ(IntOf("top.failed2"), 1);
}

TEST_F(AssertionRun, SysKillFlushesADeferredAssertionsQueuedReport) {
  ArmInTurn({Control(vpiAssertionSysKill, nullptr)});
  Run(kDeferredFailing);

  EXPECT_EQ(IntOf("top.failed1"), 0);
  EXPECT_EQ(IntOf("top.failed2"), 0);
}

TEST_F(AssertionRun, DisableLeavesADeferredAssertionsQueuedReport) {
  ArmInTurn({Control(vpiAssertionDisable, "top.a1")});
  Run(kDeferredFailing);

  EXPECT_EQ(IntOf("top.failed1"), 1);
  EXPECT_EQ(IntOf("top.failed2"), 1);
}

TEST_F(AssertionRun, ARefusedResetLeavesADeferredAssertionsQueuedReport) {
  ArmInTurn({[] {
    Control(vpiAssertionLock, "top.a1")();
    EXPECT_EQ(vpi_control(vpiAssertionReset,
                          vpi_handle_by_name(VpiText("top.a1"), nullptr)),
              0);
  }});
  Run(kDeferredFailing);

  EXPECT_EQ(IntOf("top.failed1"), 1);
  EXPECT_EQ(IntOf("top.failed2"), 1);
}

constexpr const char* kProceduralFailing =
    "module top;\n"
    "  logic clk = 0, a = 0;\n"
    "  int failed1 = 0, failed2 = 0;\n"
    "  always @(posedge clk) begin\n"
    "    c1: assert property (a) else failed1++;\n"
    "    c2: assert property (a) else failed2++;\n"
    "    $arm;\n"
    "  end\n"
    "  initial begin\n"
    "    #5 clk = 1;\n"
    "    #5 clk = 0;\n"
    "    #5 clk = 1;\n"
    "  end\n"
    "endmodule\n";

TEST_F(AssertionRun, ResetFlushesAProceduralAssertionsPendingInstance) {
  ArmInTurn({Control(vpiAssertionReset, "top.c1")});
  Run(kProceduralFailing);

  EXPECT_EQ(IntOf("top.failed1"), 1);
  EXPECT_EQ(IntOf("top.failed2"), 2);
}

TEST_F(AssertionRun, WithNoControlEachPendingInstanceFails) {
  Run(kProceduralFailing);

  EXPECT_EQ(IntOf("top.failed1"), 2);
  EXPECT_EQ(IntOf("top.failed2"), 2);
}

}  // namespace
