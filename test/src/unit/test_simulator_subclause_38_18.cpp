#include <gtest/gtest.h>

#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_vpi_run.h"
#include "helpers_sealed_design_run.h"
#include "preprocessor/protect_processing.h"
#include "simulator/net.h"
#include "simulator/sim_context.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiHandleSim : public ::testing::Test {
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

TEST_F(VpiHandleSim, HandleReturnsNullptrForNullRef) {
  vpiHandle result = vpi_handle(vpiModule, nullptr);
  EXPECT_EQ(result, nullptr);
}

TEST_F(VpiHandleSim, HandleReturnsNullptrForNoMatch) {
  auto* mod = vpi_ctx_.CreateModule("top", "top");

  vpiHandle result = vpi_handle(vpiNet, VpiHandleOf(mod));
  EXPECT_EQ(result, nullptr);
}

TEST_F(VpiHandleSim, ARelationTheReferenceDoesNotDrawIsNull) {
  VpiObject net;
  net.type = vpiNet;
  for (int type : {vpiClassObj, vpiActual, vpiUdpDefn, vpiPattern, vpiIndex,
                   vpiFunction, vpiTchkNotifier, vpiNetTypedefAlias, vpiWith}) {
    EXPECT_EQ(vpi_handle(type, VpiHandleOf(&net)), nullptr) << type;
  }
  VpiObject assertion;
  assertion.type = vpiImmediateAssert;
  EXPECT_EQ(vpi_handle(vpiTypespec, VpiHandleOf(&assertion)), nullptr);
}

class RelationsOfARun : public VpiDesignRun {};

TEST_F(RelationsOfARun, ASwitchsTerminalReachesItsSwitch) {
  Run("module top; wire a, b; logic en;\n"
      "  tran t1(a, b); tranif1 t2(a, b, en);\n"
      "endmodule\n");
  for (const char* name : {"t1", "t2"}) {
    vpiHandle sw = Named(vpiPrimitive, By("top"), name);
    ASSERT_NE(sw, nullptr) << name;
    EXPECT_EQ(vpi_get(vpiType, sw), vpiSwitch) << name;
    const std::vector<vpiHandle> kTerms = ObjectsOf(vpiPrimTerm, sw);
    ASSERT_FALSE(kTerms.empty()) << name;
    for (vpiHandle term : kTerms) {
      EXPECT_EQ(VpiObjectOf(vpi_handle(vpiPrimitive, term)), VpiObjectOf(sw))
          << name;
    }
  }
}

constexpr const char* kChildInstance =
    "module child(input logic i); wire n; endmodule\n"
    "module top; logic i; wire w; child c(i); endmodule\n";

TEST_F(RelationsOfARun, AnInstanceReachesItsParentAlongASingleArrow) {
  Run(kChildInstance);
  vpiHandle port = Named(vpiPort, By("top.c"), "i");
  ASSERT_NE(port, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiModule, port)), VpiObjectOf(By("top.c")));
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiModule, By("top.c"))),
            VpiObjectOf(By("top")));
}

TEST_F(RelationsOfARun, DISABLED_AOneToManyRelationIsNotFollowed) {
  Run(kChildInstance);
  EXPECT_EQ(vpi_handle(vpiPort, By("top.c")), nullptr);
  EXPECT_EQ(vpi_handle(vpiNet, By("top.c")), nullptr);
  EXPECT_EQ(vpi_handle(vpiNet, By("top")), nullptr);
  EXPECT_EQ(vpi_handle(vpiModule, By("top")), nullptr);
  EXPECT_FALSE(ObjectsOf(vpiPort, By("top.c")).empty());
  EXPECT_FALSE(ObjectsOf(vpiNet, By("top")).empty());
}

constexpr std::string_view kKey = "relation-key";

class RelationsOfASealedRun : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    RunUnderKey(EncryptEnvelopes("`pragma protect begin\n"
                                 "module secret; logic [3:0] r; endmodule\n"
                                 "`pragma protect end\n"
                                 "module clear; endmodule\n"
                                 "module t; logic [3:0] p; secret u(); "
                                 "clear c();\n"
                                 "  initial $noop; endmodule\n",
                                 kKey),
                kKey, f_);
  }

  static PLI_INT32 ErrorLevel() {
    s_vpi_error_info info = {};
    return vpi_chk_error(&info);
  }
};

TEST_F(RelationsOfASealedRun, HandleProtectedObjectIsAnError) {
  vpiHandle sealed = By("t.u");
  vpiHandle clear = By("t.c");
  vpiHandle top = By("t");
  ASSERT_NE(sealed, nullptr);
  ASSERT_NE(clear, nullptr);
  EXPECT_EQ(vpi_handle(vpiModule, sealed), nullptr);
  const PLI_INT32 kSealed = ErrorLevel();
  EXPECT_EQ(kSealed, vpiError);
  vpiHandle parent = vpi_handle(vpiModule, clear);
  const PLI_INT32 kClear = ErrorLevel();
  EXPECT_EQ(kClear, 0);
  EXPECT_EQ(VpiObjectOf(parent), VpiObjectOf(top));
}

}  // namespace
}  // namespace delta
