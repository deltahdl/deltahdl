#include <gtest/gtest.h>

#include <string>

#include "helpers_vpi_save_restore_probe.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

using VpiGetDataSim = VpiSaveRestoreSim;

int ReadRestartLocationCb(s_cb_data* cb) {
  const char* path = vpi_get_str(vpiSaveRestartLocation, nullptr);
  *reinterpret_cast<std::string*>(cb->user_data) =
      path != nullptr ? path : "(none)";
  return 0;
}

TEST_F(VpiGetDataSim, TheSaveRestartLocationIsReadableFromARestartRoutine) {
  vpi_ctx_.SetSaveRestartLocation("run.save");
  for (int reason : {cbStartOfRestart, cbEndOfRestart}) {
    std::string location;
    DispatchWith(reason, ReadRestartLocationCb, &location);
    EXPECT_EQ(location, "run.save") << reason;
  }
}

}  // namespace
}  // namespace delta
