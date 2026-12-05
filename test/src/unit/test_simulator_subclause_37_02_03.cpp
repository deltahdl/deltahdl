#include <gtest/gtest.h>

#include <vector>

#include "fixture_vpi_run.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiHandleComparison : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext ctx_;
};

TEST_F(VpiHandleComparison, ACallbackIsNotFoundThroughAnotherObject) {
  VpiHandle watched = ctx_.CreateModule("watched", "watched");
  VpiHandle unwatched = ctx_.CreateModule("unwatched", "unwatched");

  s_cb_data data = {};
  data.reason = cbValueChange;
  data.obj = VpiHandleOf(watched);
  ASSERT_NE(vpi_register_cb(&data), nullptr);

  EXPECT_EQ(vpi_iterate(vpiCallback, VpiHandleOf(unwatched)), nullptr);
}

class CallbacksThroughHandedOutHandles : public VpiDesignRun {};

TEST_F(CallbacksThroughHandedOutHandles,
       ACallbackIsFoundThroughAnyHandleToItsObject) {
  Run("module top; struct packed { int a; reg [0:7] b; } ps; endmodule");
  vpiHandle ps = By("top.ps");
  vpiHandle member = By("top.ps.b");
  ASSERT_NE(ps, nullptr);
  ASSERT_NE(member, nullptr);
  vpiHandle member_bit = vpi_handle_by_index(member, 7);
  vpiHandle ps0 = vpi_handle_by_index(ps, 0);
  vpiHandle ps1 = vpi_handle_by_index(ps, 1);
  ASSERT_NE(member_bit, nullptr);
  ASSERT_NE(ps0, nullptr);
  ASSERT_NE(ps1, nullptr);
  ASSERT_NE(ps0, member_bit);

  s_cb_data data = {};
  data.reason = cbValueChange;
  data.obj = member_bit;
  vpiHandle cb = vpi_register_cb(&data);
  ASSERT_NE(cb, nullptr);

  std::vector<vpiHandle> seen = ObjectsOf(vpiCallback, ps0);
  ASSERT_EQ(seen.size(), 1u);
  EXPECT_EQ(seen[0], cb);
  EXPECT_TRUE(ObjectsOf(vpiCallback, ps1).empty());
}

}  // namespace
}  // namespace delta
