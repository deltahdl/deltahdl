#include <gtest/gtest.h>

#include <vector>

#include "fixture_simulator.h"
#include "helpers_sealed_design_run.h"
#include "helpers_stmt_callbacks.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

int& ModuleWideRemovals() {
  static int removed = -1;
  return removed;
}

PLI_INT32 RemoveModuleWideCalltf(PLI_BYTE8*) {
  ModuleWideRemovals() = vpi_remove_cb(ModuleWideStmtCallback());
  return 0;
}

TEST_F(StmtCallbacksOfARun, TheOneHandleRemovesItFromEveryStatement) {
  ModuleWideRemovals() = -1;
  s_vpi_systf_data task = {};
  task.type = vpiSysTask;
  task.tfname = VpiText("$unwatch");
  task.calltf = &RemoveModuleWideCalltf;
  ASSERT_NE(vpi_register_systf(&task), nullptr);
  RunWatchingTop(
      "module top; int a, b, c;\n"
      "  initial begin a = 1; #1 $unwatch; b = 2; #1 c = 3; end\n"
      "endmodule\n");
  EXPECT_EQ(ModuleWideRemovals(), 1);
  EXPECT_EQ(StmtTypesCalled(),
            (std::vector<int>{vpiBegin, vpiAssignment, vpiDelayControl,
                              vpiSysTaskCall}));
}

TEST_F(StmtCallbacksOfARun, ModuleWithNoStatementsFiresNothing) {
  RunWatchingTop("module top; int a; wire w; endmodule\n");
  EXPECT_NE(ModuleWideStmtCallback(), nullptr);
  EXPECT_TRUE(StmtCalls().empty());
}

TEST_F(StmtCallbacksOfARun, StatementOfAnotherInstanceCallsNothing) {
  WatchStatementsOf("top.a");
  Run("module sub; int s; initial s = 1; endmodule\n"
      "module top; sub a(); sub b(); endmodule\n");
  EXPECT_NE(ModuleWideStmtCallback(), nullptr);
  EXPECT_EQ(StmtCalls(), (std::vector<StmtCall>{{vpiAssignment, 0}}));
}

TEST_F(StmtCallbacksOfARun, RegistrationOnOneStatementReachesNoSibling) {
  WatchStatementsOf("top.nb");
  Run("module top; int a, b;\n"
      "  initial begin begin : nb a = 1; end b = 2; end\n"
      "endmodule\n");
  EXPECT_NE(ModuleWideStmtCallback(), nullptr);
  EXPECT_EQ(StmtCalls(), (std::vector<StmtCall>{{vpiNamedBegin, 0}}));
}

TEST(ModuleWideCallbackInASealedRun, AStatementInAnEnvelopeIsLeftOut) {
  VpiContext ctx;
  SetGlobalVpiContext(&ctx);
  WatchStatementsOf("t");
  SimFixture f;
  RunUnderKey(SealedStatementsDesign(), kSealedStatementsKey, f);
  SetGlobalVpiContext(nullptr);
  EXPECT_NE(ModuleWideStmtCallback(), nullptr);
  EXPECT_EQ(StmtTypesCalled(),
            (std::vector<int>{vpiNamedBegin, vpiAssignment}));
}

}  // namespace
}  // namespace delta
