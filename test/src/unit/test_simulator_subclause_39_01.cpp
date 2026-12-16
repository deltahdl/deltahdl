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
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

TEST_F(AssertionApiGeneral, AssertionSystemCallbacksArePlaceable) {
  s_cb_data data = {};
  data.reason = cbAssertionSysOff;
  data.cb_rtn = &SimulationCallback;
  EXPECT_NE(vpi_register_cb(&data), nullptr);
}

TEST_F(AssertionApiGeneral, AssertionControlFunctionsAct) {
  EXPECT_EQ(vpi_control(vpiAssertionSysOff, static_cast<vpiHandle>(nullptr)),
            1);
  EXPECT_FALSE(vpi_ctx_.Assertions().AssertionsStarted());
}

}  // namespace
}  // namespace delta
