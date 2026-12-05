#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "simulator/assertion_api.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_coverage.h"
#include "simulator/vpi_globals.h"

namespace delta {
namespace {

class AssertionCapabilities : public ::testing::Test {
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

TEST_F(AssertionCapabilities, CoverageToolsReadTheAssertionTallies) {
  AssertionCoverageCounters counters;
  counters.attempts = 7;
  counters.successes = 4;
  counters.vacuous_successes = 1;
  counters.failures = 1;
  counters.killed = 1;

  EXPECT_EQ(
      AssertionStatusQuery(CoverageProperty::kAssertAttemptCovered, counters),
      7u);
  EXPECT_EQ(
      AssertionStatusQuery(CoverageProperty::kAssertSuccessCovered, counters),
      4u);
  EXPECT_EQ(
      AssertionStatusQuery(CoverageProperty::kAssertFailureCovered, counters),
      1u);

  InstanceCoverage instance;
  instance.assertions.total = 3;
  instance.assertions.covered = 2;
  EXPECT_EQ(InstanceCoverageCount(CoverageProperty::kAssertCoverage, instance),
            2u);
}

TEST_F(AssertionCapabilities, DebugToolsFollowAnAttemptStepByStep) {
  std::vector<AssertionStepDetail> steps;
  api_.PlaceAssertionCallback(
      cbAssertionStepSuccess, "handshake_p", vpiAssert,
      [&steps](const AssertionCallbackArgs& args) {
        if (args.info != nullptr) steps.push_back(args.info->step);
      },
      nullptr);

  AssertionAttemptInfo matched;
  matched.attempt_start_time = 10;
  matched.step.matched_exprs = {"req"};
  matched.step.state_from = 0;
  matched.step.state_to = 2;
  api_.DeliverAssertionEvent("handshake_p", cbAssertionStepSuccess, 12,
                             matched);

  AssertionAttemptInfo failed;
  failed.attempt_start_time = 10;
  failed.step.matched_exprs = {"req", "ack"};
  failed.step.state_from = 2;
  failed.step.state_to = 1;
  api_.DeliverAssertionEvent("handshake_p", cbAssertionStepFailure, 13, failed);

  ASSERT_EQ(steps.size(), 2u);
  EXPECT_EQ(steps[0].state_from, 0);
  EXPECT_EQ(steps[0].state_to, 2);
  EXPECT_EQ(steps[1].state_from, 2);
  ASSERT_EQ(steps[1].matched_exprs.size(), 2u);
  EXPECT_EQ(steps[1].matched_exprs.back(), "ack");
}

}  // namespace
}  // namespace delta
