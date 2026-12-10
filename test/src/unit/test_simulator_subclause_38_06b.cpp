#include <gtest/gtest.h>

#include <string_view>
#include <utility>
#include <vector>

#include "fixture_vpi_run.h"
#include "helpers_sealed_design_run.h"
#include "preprocessor/protect_processing.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class PropertiesOfARun : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    Run("module top; int v;\n"
        "  function int f; return 0; endfunction\n"
        "  initial $noop;\n"
        "endmodule\n");
  }

  static void ExpectUndefinedWithAnError(int prop, vpiHandle obj,
                                         const char* label) {
    EXPECT_EQ(vpi_get(prop, obj), vpiUndefined) << label;
    const PLI_INT32 kLevel = vpi_chk_error(nullptr);
    EXPECT_NE(kLevel, 0) << label;
    EXPECT_EQ(vpi_get64(prop, obj), vpiUndefined) << label;
    const PLI_INT32 kLevel64 = vpi_chk_error(nullptr);
    EXPECT_NE(kLevel64, 0) << label;
  }
};

TEST_F(PropertiesOfARun, GetTypeForModule) {
  ASSERT_NE(By("top"), nullptr);
  EXPECT_EQ(vpi_get(vpiType, By("top")), vpiModule);
}

TEST_F(PropertiesOfARun, APropertyAFunctionHasIsAnswered) {
  vpiHandle f = Named(vpiFunction, By("top"), "f");
  ASSERT_NE(f, nullptr);
  EXPECT_NE(vpi_get(vpiFuncType, f), vpiUndefined);
  const PLI_INT32 kLevel = vpi_chk_error(nullptr);
  EXPECT_EQ(kLevel, 0);
}

TEST_F(PropertiesOfARun, DISABLED_APropertyNotDrawnOnTheKindIsUndefined) {
  vpiHandle top = By("top");
  vpiHandle v = By("top.v");
  ASSERT_NE(top, nullptr);
  ASSERT_NE(v, nullptr);
  const std::vector<std::pair<const char*, int>> kProps = {
      {"vpiDelayType", vpiDelayType}, {"vpiFuncType", vpiFuncType},
      {"vpiUserDefn", vpiUserDefn},   {"vpiDistType", vpiDistType},
      {"vpiTagged", vpiTagged},       {"vpiSoft", vpiSoft},
      {"vpiPacked", vpiPacked},
  };
  for (const auto& [kName, kProp] : kProps) {
    EXPECT_EQ(vpi_get(kProp, top), vpiUndefined) << kName << " of a module";
  }
  EXPECT_EQ(vpi_get(vpiFuncType, v), vpiUndefined) << "vpiFuncType of an int";
  EXPECT_EQ(vpi_get(vpiDistType, v), vpiUndefined) << "vpiDistType of an int";
}

TEST_F(PropertiesOfARun, DISABLED_ACodeNamingNoPropertyIsAnError) {
  ExpectUndefinedWithAnError(987654, By("top"), "unknown code");
}

TEST_F(PropertiesOfARun, DISABLED_AStringPropertyIsAnError) {
  ExpectUndefinedWithAnError(vpiName, By("top"), "vpiName");
  ExpectUndefinedWithAnError(vpiFullName, By("top.v"), "vpiFullName");
}

constexpr std::string_view kSealedKey = "property-key";

class PropertiesOfASealedRun : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    RunUnderKey(EncryptEnvelopes("`pragma protect begin\n"
                                 "module secret; timeunit 1ns/1ps; endmodule\n"
                                 "`pragma protect end\n"
                                 "module clear; timeunit 1ns/1ps; endmodule\n"
                                 "module t; timeunit 1ns/1ps;\n"
                                 "  secret u(); clear c();\n"
                                 "  initial $noop; endmodule\n",
                                 kSealedKey),
                kSealedKey, f_);
  }
};

TEST_F(PropertiesOfASealedRun, ProtectedObjectQueryReturnsVpiUndefined) {
  vpiHandle sealed = By("t.u");
  vpiHandle clear = By("t.c");
  ASSERT_NE(sealed, nullptr);
  ASSERT_NE(clear, nullptr);

  EXPECT_EQ(vpi_get(vpiTimePrecision, clear), -12);
  const PLI_INT32 kClear = vpi_chk_error(nullptr);
  EXPECT_EQ(kClear, 0);
  EXPECT_EQ(vpi_get(vpiTimePrecision, sealed), vpiUndefined);
  const PLI_INT32 kSealed = vpi_chk_error(nullptr);
  EXPECT_NE(kSealed, 0);
}

TEST_F(PropertiesOfASealedRun,
       ProtectedObjectStillReportsItsTypeAndIsProtectedAsTrue) {
  vpiHandle sealed = By("t.u");
  ASSERT_NE(sealed, nullptr);

  EXPECT_EQ(vpi_get(vpiType, sealed), vpiModule);
  EXPECT_EQ(vpi_get(vpiIsProtected, sealed), 1);
  const PLI_INT32 kLevel = vpi_chk_error(nullptr);
  EXPECT_EQ(kLevel, 0);
  EXPECT_EQ(vpi_get(vpiIsProtected, By("t.c")), 0);
}

}  // namespace
}  // namespace delta
