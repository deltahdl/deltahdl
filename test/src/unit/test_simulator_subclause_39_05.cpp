#include <gtest/gtest.h>

#include <vector>

#include "simulator/assertion_api.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class AssertionControlFunctions : public ::testing::Test {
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

TEST_F(AssertionControlFunctions, TheSystemIsControlledThroughVpiControl) {
  VpiHandle scope = vpi_ctx_.CreateModule("dut", "dut");

  EXPECT_EQ(vpi_control(vpiAssertionSysOff, static_cast<vpiHandle>(nullptr)),
            1);
  EXPECT_FALSE(api_.AssertionsStarted());
  EXPECT_TRUE(api_.LastControlGlobal());

  EXPECT_EQ(vpi_control(vpiAssertionSysOn, scope), 1);
  EXPECT_TRUE(api_.AssertionsStarted());
  EXPECT_FALSE(api_.LastControlGlobal());
}

std::vector<int>& CalledReasons() {
  static std::vector<int> reasons;
  return reasons;
}

PLI_INT32 RecordSystemCallback(p_cb_data data) {
  CalledReasons().push_back(data->reason);
  return 0;
}

TEST_F(AssertionControlFunctions, ASystemControlCallsItsSystemCallback) {
  CalledReasons().clear();
  for (int reason : {cbAssertionSysOff, cbAssertionSysOn, cbAssertionSysReset,
                     cbAssertionSysLock}) {
    s_cb_data data = {};
    data.reason = reason;
    data.cb_rtn = &RecordSystemCallback;
    ASSERT_NE(vpi_register_cb(&data), nullptr);
  }

  auto* none = static_cast<vpiHandle>(nullptr);
  EXPECT_EQ(vpi_control(vpiAssertionSysOff, none), 1);
  EXPECT_EQ(vpi_control(vpiAssertionSysOn, none), 1);
  EXPECT_EQ(vpi_control(vpiAssertionSysReset, none), 1);
  EXPECT_EQ(vpi_control(vpiAssertionSysLock, none), 1);
  EXPECT_EQ(vpi_control(vpiAssertionSysOff, none), 0);

  EXPECT_EQ(CalledReasons(),
            (std::vector<int>{cbAssertionSysOff, cbAssertionSysOn,
                              cbAssertionSysReset, cbAssertionSysLock}));
}

}  // namespace
}  // namespace delta
