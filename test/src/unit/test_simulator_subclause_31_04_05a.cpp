#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "parser/ast_specify.h"
#include "simulator/lowerer.h"
#include "simulator/specify.h"
#include "simulator/specify_timing_check.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(TimingCheckCommandSim, PeriodEntryStored) {
  SpecifyManager mgr;
  TimingCheckEntry tc;
  tc.kind = TimingCheckKind::kPeriod;
  tc.ref_signal = "clk";
  tc.ref_edge = SpecifyEdge::kPosedge;
  tc.limit = 50;
  mgr.AddTimingCheck(tc);
  ASSERT_EQ(mgr.GetTimingChecks().size(), 1u);
  const auto& stored = mgr.GetTimingChecks()[0];
  EXPECT_EQ(stored.kind, TimingCheckKind::kPeriod);
  EXPECT_EQ(stored.ref_signal, "clk");
  EXPECT_EQ(stored.ref_edge, SpecifyEdge::kPosedge);
  EXPECT_TRUE(stored.data_signal.empty());
  EXPECT_EQ(stored.limit, 50u);
}

TEST(TimingCheckCommandSim, PeriodSimulates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  specify\n"
      "    $period(posedge clk, 50);\n"
      "  endspecify\n"
      "  initial x = 8'd77;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 77u);
}

}  // namespace
