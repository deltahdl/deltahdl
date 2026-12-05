#pragma once

#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_user.h"

using namespace delta;

class VpiSaveRestoreSim : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  void DispatchWith(int reason, int (*cb_rtn)(s_cb_data*), void* probe) {
    s_cb_data reg = {};
    reg.reason = reason;
    reg.cb_rtn = cb_rtn;
    reg.user_data = static_cast<PLI_BYTE8*>(probe);
    ASSERT_NE(vpi_register_cb(&reg), nullptr);
    vpi_ctx_.DispatchCallbacks(reason);
  }

  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  ReadTrackedDiagEngine diag_{mgr_};
  Diagnosed diagnosed_{diag_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
};
