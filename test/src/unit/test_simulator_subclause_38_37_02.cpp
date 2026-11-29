#include <gtest/gtest.h>

#include <type_traits>

#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VlogStartupArrayInitialization : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext vpi_ctx_;
};

namespace {

void RegisterTaskAndFunction() {
  s_vpi_systf_data task = {};
  task.type = vpiSysTask;
  task.tfname = VpiText("$list_nets");
  vpi_register_systf(&task);

  s_vpi_systf_data func = {};
  func.type = vpiSysFunc;
  func.sysfunctype = vpiIntFunc;
  func.tfname = VpiText("$my_random");
  vpi_register_systf(&func);
}

int ReportCpuAtEnd(s_cb_data*) { return 0; }

void InstallEndOfSimulationCallback() {
  s_cb_data cb = {};
  cb.reason = cbEndOfSimulation;
  cb.cb_rtn = &ReportCpuAtEnd;
  vpi_register_cb(&cb);
}

}  // namespace

TEST_F(VlogStartupArrayInitialization, ArrayRegistersUserTasksAndFunctions) {
  VlogStartupRoutine routines[] = {
      &RegisterTaskAndFunction,
      nullptr,
  };

  InvokeVlogStartupRoutines(routines);

  ASSERT_EQ(vpi_ctx_.RegisteredSystfs().size(), 2u);
  EXPECT_STREQ(vpi_ctx_.RegisteredSystfs()[0].tfname, "$list_nets");
  EXPECT_EQ(vpi_ctx_.RegisteredSystfs()[0].type, vpiSysTask);
  EXPECT_STREQ(vpi_ctx_.RegisteredSystfs()[1].tfname, "$my_random");
  EXPECT_EQ(vpi_ctx_.RegisteredSystfs()[1].type, vpiSysFunc);
}

TEST_F(VlogStartupArrayInitialization, ArrayPerformsAnyOtherDesiredTask) {
  VlogStartupRoutine routines[] = {
      &InstallEndOfSimulationCallback,
      nullptr,
  };

  InvokeVlogStartupRoutines(routines);

  EXPECT_TRUE(vpi_ctx_.RegisteredSystfs().empty());
  ASSERT_EQ(vpi_ctx_.RegisteredCallbacks().size(), 1u);
  EXPECT_EQ(vpi_ctx_.RegisteredCallbacks()[0].reason, cbEndOfSimulation);
  EXPECT_EQ(vpi_ctx_.RegisteredCallbacks()[0].cb_rtn, &ReportCpuAtEnd);
}

TEST_F(VlogStartupArrayInitialization, ToolSuppliesTheArrayTheStandardDefines) {
  EXPECT_TRUE(
      (std::is_same_v<std::remove_extent_t<decltype(vlog_startup_routines)>,
                      void (*)()>));
}

TEST_F(VlogStartupArrayInitialization, SuppliedArrayHoldsOnlyItsTerminator) {
  EXPECT_EQ(vlog_startup_routines[0], nullptr);

  InvokeVlogStartupRoutines(vlog_startup_routines);

  EXPECT_TRUE(vpi_ctx_.RegisteredSystfs().empty());
  EXPECT_TRUE(vpi_ctx_.RegisteredCallbacks().empty());
}

}  // namespace
}  // namespace delta
