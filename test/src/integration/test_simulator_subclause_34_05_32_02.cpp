#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_sealed_design_run.h"
#include "helpers_viewport_probe.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"

namespace delta {
namespace {

class ViewportGrantInABoundRun : public ::testing::Test {
 protected:
  void SetUp() override {
    SetGlobalVpiContext(&ctx_);
    RegisterViewportProbe();
    RunBoundFromALibrary(SealedViewportDesignSource(), kViewportExchangeKey,
                         f_);
  }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext ctx_;
  SimFixture f_;
};

TEST_F(ViewportGrantInABoundRun, AReadObjectIsReachedByName) {
  EXPECT_TRUE(g_viewport_seen.read_reached);
}

TEST_F(ViewportGrantInABoundRun, AReadObjectRefusesAWrite) {
  EXPECT_TRUE(g_viewport_seen.read_put_refused);
}

TEST_F(ViewportGrantInABoundRun, AReadWriteObjectTakesAWrite) {
  EXPECT_EQ(g_viewport_seen.read_write_value, 9);
}

TEST_F(ViewportGrantInABoundRun, AnObjectNoViewportNamesIsNotReached) {
  EXPECT_FALSE(g_viewport_seen.shut_reached);
}

}  // namespace
}  // namespace delta
