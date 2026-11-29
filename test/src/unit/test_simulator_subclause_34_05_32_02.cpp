#include <gtest/gtest.h>

#include <string>

#include "common/envelope_viewport.h"
#include "common/source_mgr.h"
#include "elaborator/rtlir.h"
#include "fixture_simulator.h"
#include "helpers_sealed_design_run.h"
#include "helpers_viewport_probe.h"
#include "parser/ast_design.h"
#include "preprocessor/protect_processing.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class ViewportGrantInARun : public ::testing::Test {
 protected:
  void SetUp() override {
    SetGlobalVpiContext(&ctx_);
    RegisterViewportProbe();
    RunUnderKey(SealedViewportDesignSource(), kViewportExchangeKey, f_);
  }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext ctx_;
  SimFixture f_;
};

TEST_F(ViewportGrantInARun, AReadObjectIsReachedByName) {
  EXPECT_TRUE(g_viewport_seen.read_reached);
}

TEST_F(ViewportGrantInARun, AReadObjectsSizeIsRead) {
  EXPECT_EQ(g_viewport_seen.read_size, 8);
}

TEST_F(ViewportGrantInARun, AReadObjectIsStillProtected) {
  EXPECT_EQ(g_viewport_seen.read_protected, 1);
}

TEST_F(ViewportGrantInARun, AReadObjectRefusesAWrite) {
  EXPECT_TRUE(g_viewport_seen.read_put_refused);
}

TEST_F(ViewportGrantInARun, AReadWriteObjectIsReachedByName) {
  EXPECT_TRUE(g_viewport_seen.read_write_reached);
}

TEST_F(ViewportGrantInARun, AReadWriteObjectTakesAWrite) {
  EXPECT_EQ(g_viewport_seen.read_write_value, 9);
}

TEST_F(ViewportGrantInARun, AnObjectNoViewportNamesIsNotReached) {
  EXPECT_FALSE(g_viewport_seen.shut_reached);
  EXPECT_TRUE(g_viewport_seen.shut_refused);
}

struct PartialGrantSeen {
  bool undefined_reached = true;
  bool generated_reached = false;
};

PartialGrantSeen g_partial;

PLI_INT32 ReadPartialGrantsCalltf(PLI_BYTE8*) {
  g_partial.undefined_reached =
      vpi_handle_by_name(VpiText("t.u1.undefined"), nullptr) != nullptr;
  g_partial.generated_reached =
      vpi_handle_by_name(VpiText("t.u1.g.q"), nullptr) != nullptr;
  return 0;
}

std::string PartiallyGrantedSource() {
  const std::string kAuthored =
      "`pragma protect begin\n"
      "`pragma protect viewport = (object = \"secret.undefined\", access = "
      "\"x\")\n"
      "`pragma protect viewport = (object = \"secret.g.q\", access = \"r\")\n"
      "module secret #(parameter P = 0);\n"
      "  logic [7:0] undefined;\n"
      "  if (P) begin : g\n"
      "    logic [7:0] q;\n"
      "  end\n"
      "endmodule\n"
      "`pragma protect end\n"
      "module t;\n"
      "  secret #(.P(0)) u0();\n"
      "  secret #(.P(1)) u1();\n"
      "  initial $probe;\n"
      "endmodule\n";
  return EncryptEnvelopes(kAuthored, kViewportExchangeKey);
}

class PartialViewportGrantInARun : public ::testing::Test {
 protected:
  void SetUp() override {
    SetGlobalVpiContext(&ctx_);
    g_partial = PartialGrantSeen();
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$probe");
    data.calltf = &ReadPartialGrantsCalltf;
    ASSERT_NE(vpi_register_systf(&data), nullptr);
    RunUnderKey(PartiallyGrantedSource(), kViewportExchangeKey, f_);
  }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext ctx_;
  SimFixture f_;
};

TEST_F(PartialViewportGrantInARun, AnUndefinedAccessLeavesItsObjectSealed) {
  EXPECT_FALSE(g_partial.undefined_reached);
}

TEST_F(PartialViewportGrantInARun, AnInstanceThatGeneratedTheObjectIsGranted) {
  EXPECT_TRUE(g_partial.generated_reached);
}

TEST(ViewportGrantOutsideARun, AViewportNamingNothingGrantsNothing) {
  VpiContext vpi_ctx;
  SetGlobalVpiContext(&vpi_ctx);
  SimFixture f;
  EnvelopeViewport viewport;
  viewport.object = "absent.q";
  viewport.access = std::string(kViewportReadAccess);
  f.mgr.AddViewport(viewport);
  CompilationUnit unit;
  RtlirModule top;
  top.name = "t";
  RtlirDesign design;
  design.compilation_unit = &unit;
  design.top_modules = {&top};
  vpi_ctx.Attach(f.ctx, &design);
  EXPECT_EQ(vpi_handle_by_name(VpiText("absent.q"), nullptr), nullptr);
  SetGlobalVpiContext(nullptr);
}

}  // namespace
}  // namespace delta
