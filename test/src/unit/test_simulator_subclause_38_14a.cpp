#include <gtest/gtest.h>

#include <algorithm>
#include <deque>
#include <vector>

#include "common/arena.h"
#include "fixture_vpi_run.h"
#include "simulator/scheduler.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiGetUserDataSim : public ::testing::Test {
 protected:
  void SetUp() override {
    vpi_ctx_.SetScheduler(&scheduler_);
    SetGlobalVpiContext(&vpi_ctx_);
  }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiHandle MakeCall(int type) {
    VpiHandle obj = vpi_ctx_.CreateModule("c", "c");
    obj->type = type;
    obj->user_defined = true;
    return obj;
  }

  Arena arena_;
  Scheduler scheduler_{arena_};
  VpiContext vpi_ctx_;
};

TEST_F(VpiGetUserDataSim, ReturnsValueAssociatedByPut) {
  VpiHandle call = MakeCall(vpiSysFuncCall);
  int marker = 0;
  ASSERT_EQ(vpi_put_userdata(VpiHandleOf(call), &marker), 1);

  EXPECT_EQ(vpi_get_userdata(VpiHandleOf(call)), &marker);
  EXPECT_EQ(vpi_ctx_.LastError().level, 0);
}

TEST_F(VpiGetUserDataSim, ReturnsNullWhenNothingAssociated) {
  VpiHandle call = MakeCall(vpiSysTaskCall);

  EXPECT_EQ(vpi_get_userdata(VpiHandleOf(call)), nullptr);
}

TEST_F(VpiGetUserDataSim, ReturnsNullForNullHandle) {
  EXPECT_EQ(vpi_get_userdata(nullptr), nullptr);
  EXPECT_EQ(vpi_ctx_.LastError().level, kVpiError);
}

TEST_F(VpiGetUserDataSim, ReturnsNullForNonCallHandle) {
  VpiHandle module = MakeCall(kVpiModule);

  EXPECT_EQ(vpi_get_userdata(VpiHandleOf(module)), nullptr);
  EXPECT_EQ(vpi_ctx_.LastError().level, kVpiError);
}

TEST_F(VpiGetUserDataSim, AFunctionCallNeverGivenDataReadsNull) {
  VpiHandle call = MakeCall(vpiSysFuncCall);

  EXPECT_EQ(vpi_get_userdata(VpiHandleOf(call)), nullptr);
}

TEST_F(VpiGetUserDataSim, TheLatestPutIsRead) {
  VpiHandle call = MakeCall(vpiSysTaskCall);
  int first = 0;
  int second = 0;
  ASSERT_EQ(vpi_put_userdata(VpiHandleOf(call), &first), 1);
  ASSERT_EQ(vpi_put_userdata(VpiHandleOf(call), &second), 1);

  EXPECT_EQ(vpi_get_userdata(VpiHandleOf(call)), &second);
}

std::vector<int> counts_read;

std::deque<int>& CallCounts() {
  static std::deque<int> counts;
  return counts;
}

PLI_INT32 CountCalltf(PLI_BYTE8*) {
  vpiHandle call = vpi_handle(vpiSysTfCall, nullptr);
  auto* count = static_cast<int*>(vpi_get_userdata(call));
  if (count == nullptr) count = &CallCounts().emplace_back(0);
  ++*count;
  counts_read.push_back(*count);
  vpi_put_userdata(call, count);
  return 0;
}

class UserDataOfACallInATask : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    counts_read.clear();
    CallCounts().clear();
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$count");
    data.calltf = &CountCalltf;
    ASSERT_NE(vpi_register_systf(&data), nullptr);
  }
};

TEST_F(UserDataOfACallInATask, ItLastsFromOneInvocationToTheNext) {
  Run("module top;\n"
      "  task t; $count; endtask\n"
      "  initial begin t; t; end\n"
      "endmodule\n");
  EXPECT_EQ(counts_read, (std::vector<int>{1, 2}));
}

TEST_F(UserDataOfACallInATask, EachInstanceOfItsModuleHasItsOwn) {
  Run("module child;\n"
      "  task t; $count; endtask\n"
      "  initial begin t; t; end\n"
      "endmodule\n"
      "module top; child a(); child b(); endmodule\n");
  std::vector<int> counts = counts_read;
  std::ranges::sort(counts);
  EXPECT_EQ(counts, (std::vector<int>{1, 1, 2, 2}));
}

}  // namespace
}  // namespace delta
