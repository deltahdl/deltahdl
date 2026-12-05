#include <gtest/gtest.h>

#include "simulator/assertion_api.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

int SimulationCallback(s_cb_data*) { return 0; }

class AssertionApiGeneral : public ::testing::Test {
 protected:
  void SetUp() override {
    SetGlobalVpiContext(&vpi_ctx_);
    SetGlobalAssertionApi(&api_);
  }
  void TearDown() override {
    SetGlobalAssertionApi(nullptr);
    SetGlobalVpiContext(nullptr);
  }

  VpiContext vpi_ctx_;
  AssertionApi api_;
};

TEST_F(AssertionApiGeneral, AssertionSystemCallbacksArePlaceable) {
  EXPECT_TRUE(AssertionApi::IsAssertionSysCallbackReason(cbAssertionSysOn));
  EXPECT_TRUE(AssertionApi::IsAssertionSysCallbackReason(cbAssertionSysOff));

  s_cb_data data = {};
  data.reason = cbAssertionSysOff;
  data.cb_rtn = &SimulationCallback;
  EXPECT_NE(vpi_register_cb(&data), nullptr);
}

TEST_F(AssertionApiGeneral, AssertionControlFunctionsAct) {
  EXPECT_TRUE(api_.SysControl(vpiAssertionSysOff, {}));
  EXPECT_FALSE(api_.AssertionsStarted());

  EXPECT_TRUE(api_.Control(vpiAssertionDisableFailAction, "handshake_p"));
  EXPECT_FALSE(api_.AssertionFailActionEnabled("handshake_p"));
}

}  // namespace
}  // namespace delta
