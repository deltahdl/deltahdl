#include <gtest/gtest.h>

#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

int RecordingCb(s_cb_data*) { return 0; }

class VpiCallbackSim : public ::testing::Test {
 protected:
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

TEST_F(VpiCallbackSim, RegisterCbReturnsCallbackObjectHandle) {
  s_cb_data cb = {};
  cb.reason = cbEndOfSimulation;
  vpiHandle h = vpi_register_cb(&cb);
  ASSERT_NE(h, nullptr);
  EXPECT_EQ(vpi_get(vpiType, h), vpiCallback);
}

TEST_F(VpiCallbackSim, RegisterCbStmt) {
  VpiObject stmt;
  stmt.type = vpiAssignment;
  s_cb_data cb = {};
  cb.reason = cbStmt;
  cb.obj = VpiHandleOf(&stmt);
  vpiHandle h = vpi_register_cb(&cb);
  EXPECT_NE(h, nullptr);
  EXPECT_EQ(vpi_ctx_.RegisteredCallbacks().back().reason, cbStmt);
}

TEST_F(VpiCallbackSim, RemoveCbMarksRemoved) {
  VpiObject watched;
  watched.type = vpiReg;
  s_cb_data cb = {};
  cb.reason = cbValueChange;
  cb.obj = VpiHandleOf(&watched);
  vpiHandle h = vpi_register_cb(&cb);
  ASSERT_NE(h, nullptr);

  int result = vpi_remove_cb(h);
  EXPECT_EQ(result, 1);

  EXPECT_EQ(vpi_ctx_.RegisteredCallbacks()[0].reason, -1);
}

TEST_F(VpiCallbackSim, RemoveCbNullReturnsZero) {
  EXPECT_EQ(vpi_remove_cb(nullptr), 0);
}

TEST_F(VpiCallbackSim, RegisterCbNullDataReturnsNull) {
  EXPECT_EQ(vpi_register_cb(nullptr), nullptr);
}

TEST_F(VpiCallbackSim,
       DISABLED_AReasonNoConstantNamesIsRefusedBesideAPredefinedOne) {
  s_cb_data unknown = {};
  unknown.reason = 9999;
  unknown.cb_rtn = &RecordingCb;
  vpiHandle refused = vpi_register_cb(&unknown);
  const PLI_INT32 kLevel = vpi_chk_error(nullptr);
  EXPECT_EQ(refused, nullptr);
  EXPECT_EQ(kLevel, vpiError);
  s_cb_data known = unknown;
  known.reason = cbEndOfSimulation;
  EXPECT_NE(vpi_register_cb(&known), nullptr);
}

TEST_F(VpiCallbackSim, RegisterCbStoresCbRtn) {
  s_cb_data cb = {};
  cb.reason = cbEndOfSimulation;
  cb.cb_rtn = &RecordingCb;
  vpiHandle h = vpi_register_cb(&cb);
  ASSERT_NE(h, nullptr);
  EXPECT_EQ(vpi_ctx_.RegisteredCallbacks().back().cb_rtn, &RecordingCb);
}

TEST_F(VpiCallbackSim, OnlyARegisteredCallbackWithARoutineIsDelivered) {
  EXPECT_EQ(vpi_ctx_.DeliverCallback(nullptr), 0);
  VpiObject reg;
  reg.type = vpiReg;
  EXPECT_EQ(vpi_ctx_.DeliverCallback(&reg), 0);
  VpiObject unplaced;
  unplaced.type = vpiCallback;
  unplaced.index = -1;
  EXPECT_EQ(vpi_ctx_.DeliverCallback(&unplaced), 0);
  unplaced.index = 5;
  EXPECT_EQ(vpi_ctx_.DeliverCallback(&unplaced), 0);
  s_cb_data cb = {};
  cb.reason = cbEndOfSimulation;
  VpiHandle without_routine = VpiObjectOf(vpi_register_cb(&cb));
  ASSERT_NE(without_routine, nullptr);
  EXPECT_EQ(vpi_ctx_.DeliverCallback(without_routine), 0);
}

TEST_F(VpiCallbackSim, ACallbackForAnActionStaysRegisteredOnceDelivered) {
  s_cb_data cb = {};
  cb.reason = cbEndOfSimulation;
  cb.cb_rtn = &RecordingCb;
  VpiHandle kept = VpiObjectOf(vpi_register_cb(&cb));
  ASSERT_NE(kept, nullptr);
  EXPECT_EQ(vpi_ctx_.DeliverCallback(kept), 1);
  EXPECT_EQ(vpi_ctx_.DeliverCallback(kept), 1);
}

}  // namespace
}  // namespace delta
