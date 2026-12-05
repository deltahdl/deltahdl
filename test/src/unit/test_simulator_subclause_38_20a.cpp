#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_simulator.h"
#include "helpers_protection_probe.h"
#include "helpers_sealed_design_run.h"
#include "preprocessor/protect_processing.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiHandleByMultiIndexSim : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  DiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
};

TEST_F(VpiHandleByMultiIndexSim, NullParentReturnsNullptr) {
  int indices[] = {0};
  EXPECT_EQ(vpi_handle_by_multi_index(nullptr, 1, indices), nullptr);
}

constexpr const char* kSealedAndCleartextVectors =
    "`pragma protect begin\n"
    "module secret;\n"
    "  wire [3:0] inner;\n"
    "endmodule\n"
    "`pragma protect end\n"
    "module clear;\n"
    "  wire [3:0] inner;\n"
    "endmodule\n"
    "module t;\n"
    "  secret u();\n"
    "  clear c();\n"
    "  initial $noop;\n"
    "endmodule\n";

class MultiIndexOfASealedRun : public ::testing::Test {
 protected:
  void SetUp() override {
    SetGlobalVpiContext(&ctx_);
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$noop");
    data.calltf = [](PLI_BYTE8*) -> PLI_INT32 { return 0; };
    ASSERT_NE(vpi_register_systf(&data), nullptr);
    RunUnderKey(
        EncryptEnvelopes(kSealedAndCleartextVectors, kProtectionExchangeKey),
        kProtectionExchangeKey, f_);
  }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext ctx_;
  SimFixture f_;
};

TEST_F(MultiIndexOfASealedRun, AProtectedReferenceIsAnErrorAndAClearOneIsNot) {
  VpiObject* sealed =
      NetNamedIn(vpi_handle_by_name(VpiText("u"), nullptr), "inner");
  VpiObject* clear =
      NetNamedIn(vpi_handle_by_name(VpiText("c"), nullptr), "inner");
  ASSERT_NE(sealed, nullptr);
  ASSERT_NE(clear, nullptr);
  ASSERT_TRUE(sealed->is_protected);
  PLI_INT32 indices[] = {0};

  vpiHandle from_sealed =
      vpi_handle_by_multi_index(VpiHandleOf(sealed), 1, indices);
  s_vpi_error_info sealed_info = {};
  const PLI_INT32 kSealedError = vpi_chk_error(&sealed_info);
  vpiHandle from_clear =
      vpi_handle_by_multi_index(VpiHandleOf(clear), 1, indices);
  s_vpi_error_info clear_info = {};
  const PLI_INT32 kClearError = vpi_chk_error(&clear_info);

  EXPECT_EQ(from_sealed, nullptr);
  EXPECT_EQ(kSealedError, vpiError);
  EXPECT_EQ(sealed_info.level, vpiError);
  EXPECT_NE(from_clear, nullptr);
  EXPECT_EQ(kClearError, 0);
}

}  // namespace
}  // namespace delta
