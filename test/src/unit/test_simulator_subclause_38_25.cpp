#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_vpi_run.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiMcdFlushSim : public ::testing::Test {
 protected:
  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  GuardedDiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

TEST_F(VpiMcdFlushSim, FlushingChannelOneCommitsTheToolsOutputChannelAndLog) {
  char format[] = "through-channel-one\n";
  ASSERT_EQ(vpi_mcd_printf(1, format), 20);

  EXPECT_EQ(vpi_mcd_flush(1), 0);
}

constexpr PLI_UINT32 kChannelWithNoFile = PLI_UINT32{1} << 20U;

TEST_F(VpiMcdFlushSim, AUserChannelFlushesWithoutError) {
  EXPECT_EQ(vpi_mcd_flush(kChannelWithNoFile), 0);
}

PLI_INT32 run_flush_result = 1;

PLI_INT32 FlushAChannelWithNoFile(PLI_BYTE8*) {
  run_flush_result = vpi_mcd_flush(kChannelWithNoFile);
  return 0;
}

class VpiMcdFlushInARun : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    run_flush_result = 1;
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$flush_unopened");
    data.calltf = &FlushAChannelWithNoFile;
    ASSERT_NE(vpi_register_systf(&data), nullptr);
  }
};

TEST_F(VpiMcdFlushInARun, AChannelWithNoFileFlushesWithoutError) {
  Run("module top; initial $flush_unopened; endmodule\n");
  EXPECT_EQ(run_flush_result, 0);
}

}  // namespace
}  // namespace delta
