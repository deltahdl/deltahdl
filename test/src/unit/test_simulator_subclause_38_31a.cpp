#include <gtest/gtest.h>

#include <map>
#include <string>

#include "fixture_vpi_run.h"
#include "helpers_vpi_save_restore_probe.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

using VpiPutDataSim = VpiSaveRestoreSim;

std::string g_location_in_save;
bool g_location_read_in_save = false;

int ReadLocationCb(s_cb_data*) {
  const char* path = vpi_get_str(vpiSaveRestartLocation, nullptr);
  g_location_read_in_save = path != nullptr;
  if (path != nullptr) g_location_in_save = path;
  return 0;
}

TEST_F(VpiPutDataSim, TheSaveRestartLocationIsReadableFromASaveRoutine) {
  g_location_in_save.clear();
  g_location_read_in_save = false;
  vpi_ctx_.SetSaveRestartLocation("run.save");

  DispatchWith(cbStartOfSave, ReadLocationCb, nullptr);

  ASSERT_TRUE(g_location_read_in_save);
  EXPECT_EQ(g_location_in_save, "run.save");
}

TEST_F(VpiPutDataSim, TheSaveRestartLocationIsReadableAtTheEndOfASave) {
  g_location_in_save.clear();
  g_location_read_in_save = false;
  vpi_ctx_.SetSaveRestartLocation("end.save");

  DispatchWith(cbEndOfSave, ReadLocationCb, nullptr);

  ASSERT_TRUE(g_location_read_in_save);
  EXPECT_EQ(g_location_in_save, "end.save");
}

constexpr const char* kRefusal =
    "vpi_put_data() may only be called from a cbStartOfSave or "
    "cbEndOfSave application routine";

struct WriteSeen {
  PLI_INT32 returned = -1;
  PLI_INT32 level = -1;
  std::string message;
};

std::map<int, WriteSeen> action_writes;

PLI_INT32 WriteInAction(p_cb_data cb) {
  WriteSeen seen;
  seen.returned = vpi_put_data(41, VpiText("data"), 4);
  s_vpi_error_info info = {};
  const PLI_INT32 kLevel = vpi_chk_error(&info);
  seen.level = kLevel;
  if (info.message != nullptr) seen.message = info.message;
  action_writes[cb->reason] = seen;
  return 0;
}

class PutDataOfARun : public VpiDesignRun {};

TEST_F(PutDataOfARun, ASimulationActionRoutineIsRefused) {
  action_writes.clear();
  for (const int kReason : {cbStartOfSimulation, cbEndOfSimulation}) {
    s_cb_data cb = {};
    cb.reason = kReason;
    cb.cb_rtn = &WriteInAction;
    ASSERT_NE(vpi_register_cb(&cb), nullptr);
  }
  Run("module top; int r; initial r = 1; endmodule\n");
  f_.scheduler.EndSimulation();
  for (const int kReason : {cbStartOfSimulation, cbEndOfSimulation}) {
    ASSERT_TRUE(action_writes.contains(kReason)) << kReason;
    EXPECT_EQ(action_writes[kReason].returned, 0) << kReason;
    EXPECT_EQ(action_writes[kReason].level, vpiError) << kReason;
    EXPECT_EQ(action_writes[kReason].message, kRefusal) << kReason;
  }
}

}  // namespace
}  // namespace delta
