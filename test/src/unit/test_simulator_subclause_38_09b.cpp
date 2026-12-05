#include <gtest/gtest.h>

#include <map>
#include <string>

#include "fixture_vpi_run.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

constexpr const char* kRefusal =
    "vpi_get_data() may only be called from a cbStartOfRestart or "
    "cbEndOfRestart application routine";

struct ReadSeen {
  PLI_INT32 returned = -1;
  PLI_INT32 level = -1;
  std::string message;
};

ReadSeen ReadSavedData() {
  ReadSeen seen;
  char buf[4] = {};
  seen.returned = vpi_get_data(31, buf, 2);
  s_vpi_error_info info = {};
  const PLI_INT32 kLevel = vpi_chk_error(&info);
  seen.level = kLevel;
  if (info.message != nullptr) seen.message = info.message;
  return seen;
}

ReadSeen calltf_read;

PLI_INT32 ReadSavedDataCalltf(PLI_BYTE8*) {
  calltf_read = ReadSavedData();
  return 0;
}

std::map<int, ReadSeen> action_reads;

PLI_INT32 ReadSavedDataInAction(p_cb_data cb) {
  action_reads[cb->reason] = ReadSavedData();
  return 0;
}

class SaveDataOfARun : public VpiDesignRun {};

TEST_F(SaveDataOfARun, ACalltfIsRefusedTheSavedData) {
  calltf_read = {};
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$probe");
  data.calltf = &ReadSavedDataCalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
  Run("module top; initial $probe; endmodule\n");
  EXPECT_EQ(calltf_read.returned, 0);
  EXPECT_EQ(calltf_read.level, vpiError);
  EXPECT_EQ(calltf_read.message, kRefusal);
}

TEST_F(SaveDataOfARun, ASimulationActionRoutineIsRefusedTheSavedData) {
  action_reads.clear();
  for (const int kReason : {cbStartOfSimulation, cbEndOfSimulation}) {
    s_cb_data cb = {};
    cb.reason = kReason;
    cb.cb_rtn = &ReadSavedDataInAction;
    ASSERT_NE(vpi_register_cb(&cb), nullptr);
  }
  Run("module top; int r; initial r = 1; endmodule\n");
  f_.scheduler.EndSimulation();
  for (const int kReason : {cbStartOfSimulation, cbEndOfSimulation}) {
    ASSERT_TRUE(action_reads.contains(kReason)) << kReason;
    EXPECT_EQ(action_reads[kReason].returned, 0) << kReason;
    EXPECT_EQ(action_reads[kReason].level, vpiError) << kReason;
    EXPECT_EQ(action_reads[kReason].message, kRefusal) << kReason;
  }
}

}  // namespace
}  // namespace delta
