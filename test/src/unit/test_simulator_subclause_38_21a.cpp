#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_vpi_run.h"
#include "simulator/net.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiHandleByNameSim : public ::testing::Test {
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

TEST_F(VpiHandleByNameSim, HandleByNameNullReturnsNullptr) {
  vpiHandle h = vpi_handle_by_name(nullptr, nullptr);
  EXPECT_EQ(h, nullptr);
}

TEST_F(VpiHandleByNameSim, HandleByNameFindsRuntimeVariable) {
  sim_ctx_.CreateVariable("counter", 8);
  vpi_ctx_.Attach(sim_ctx_);

  vpiHandle h = vpi_handle_by_name(VpiText("counter"), nullptr);
  ASSERT_NE(h, nullptr);
  EXPECT_EQ(vpi_get(vpiType, h), vpiReg);
}

class NamesOfARun : public VpiDesignRun {};

TEST_F(NamesOfARun, APackageMemberIsFoundByItsFullName) {
  Run("package pkg; parameter int P = 42; int pv = 8; endpackage\n"
      "module top; endmodule\n");
  vpiHandle parameter = By("pkg::P");
  ASSERT_NE(parameter, nullptr);
  EXPECT_STREQ(vpi_get_str(vpiFullName, parameter), "pkg::P");
  vpiHandle variable = By("pkg::pv");
  ASSERT_NE(variable, nullptr);
  EXPECT_STREQ(vpi_get_str(vpiFullName, variable), "pkg::pv");
}

TEST_F(NamesOfARun, ACompilationUnitItemIsNotFoundThroughItsScope) {
  Run("int g = 3;\n"
      "module top; int x = $unit::g; endmodule\n");
  EXPECT_EQ(By("$unit::g"), nullptr);
}

TEST_F(NamesOfARun, AnEscapedComponentIsFoundByItsIdentifier) {
  Run("module top; int \\my-var = 3; endmodule\n");
  vpiHandle var = By("top.\\my-var ");
  ASSERT_NE(var, nullptr);
  s_vpi_value value = {};
  value.format = vpiIntVal;
  vpi_get_value(var, &value);
  EXPECT_EQ(value.value.integer, 3);
}

TEST_F(NamesOfARun, HandleByNameFindsModule) {
  Run("module sub; endmodule\n"
      "module top; sub dut(); initial $noop; endmodule\n");
  vpiHandle h = vpi_handle_by_name(VpiText("top.dut"), nullptr);
  ASSERT_NE(h, nullptr);
  EXPECT_EQ(vpi_get(vpiType, h), vpiModule);
}

TEST_F(NamesOfARun, NameMatchingNoObjectReturnsNull) {
  Run("module top; int present; initial $noop; endmodule\n");
  ASSERT_NE(By("top.present"), nullptr);

  EXPECT_EQ(vpi_handle_by_name(VpiText("top.absent"), nullptr), nullptr);
  const PLI_INT32 kLevel = vpi_chk_error(nullptr);
  EXPECT_EQ(kLevel, 0);
}

}  // namespace
}  // namespace delta
