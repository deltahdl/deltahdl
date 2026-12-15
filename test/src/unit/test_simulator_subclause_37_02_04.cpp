#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_vpi_run.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiHandleValiditySim : public ::testing::Test {
 protected:
  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  GuardedDiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

TEST_F(VpiHandleValiditySim, NullHandleIsInvalid) {
  EXPECT_FALSE(vpi_ctx_.HandleValid(nullptr));
}

class HandleValidityInARun : public VpiDesignRun {};

TEST_F(HandleValidityInARun, FreshHandleIsValid) {
  Run("module top; int v; initial $noop; endmodule\n");
  vpiHandle v = By("top.v");
  ASSERT_NE(v, nullptr);

  EXPECT_TRUE(vpi_.HandleValid(VpiObjectOf(v)));
}

}  // namespace
}  // namespace delta
