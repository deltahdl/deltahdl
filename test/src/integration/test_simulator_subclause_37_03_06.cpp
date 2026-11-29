#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_protection_probe.h"
#include "helpers_sealed_design_run.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"

namespace delta {
namespace {

class VpiProtectionInABoundRun : public ::testing::Test {
 protected:
  void SetUp() override {
    SetGlobalVpiContext(&ctx_);
    RegisterProtectionProbe();
    RunBoundFromALibrary(SealedProtectedDesignSource(), kProtectionExchangeKey,
                         f_);
  }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext ctx_;
  SimFixture f_;
};

TEST_F(VpiProtectionInABoundRun, AnInstanceOfASealedModuleIsProtected) {
  EXPECT_EQ(g_protection_seen.sealed_protected, 1);
}

TEST_F(VpiProtectionInABoundRun, ANetDeclaredInsideItIsProtected) {
  EXPECT_EQ(g_protection_seen.inner_net_protected, 1);
}

TEST_F(VpiProtectionInABoundRun, AnInstanceOfACleartextModuleIsNot) {
  EXPECT_EQ(g_protection_seen.clear_protected, 0);
}

}  // namespace
}  // namespace delta
