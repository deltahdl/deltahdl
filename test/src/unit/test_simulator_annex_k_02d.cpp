#include <gtest/gtest.h>

#include "helpers_vpi_put_run.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class UnchangedValuePut : public VpiPutRun {
 protected:
  static void PutScalar(const char* name, PLI_INT32 scalar) {
    s_vpi_value value = {};
    value.format = vpiScalarVal;
    value.value.scalar = scalar;
    vpi_put_value(By(name), &value, nullptr, vpiNoDelay);
  }

  static void PutStrength(const char* name, PLI_INT32 logic) {
    s_vpi_strengthval strength = {logic, vpiStrongDrive, vpiStrongDrive};
    s_vpi_value value = {};
    value.format = vpiStrengthVal;
    value.value.strength = &strength;
    vpi_put_value(By(name), &value, nullptr, vpiNoDelay);
  }

  static PLI_INT32 ScalarOf(const char* name) {
    s_vpi_value value = {};
    value.format = vpiScalarVal;
    vpi_get_value(By(name), &value);
    return value.value.scalar;
  }
};

constexpr const char* kFourScalars =
    "module top;\n"
    "  logic zero = 0, one = 1, x = 1'bx, z = 1'bz;\n"
    "  initial $noop;\n"
    "endmodule\n";

TEST_F(UnchangedValuePut, ALogicLevelPutReplacesTheScalarsValue) {
  Run(kFourScalars);
  PutScalar("top.zero", vpi1);
  PutScalar("top.one", vpiX);
  PutScalar("top.x", vpiZ);
  PutStrength("top.z", vpi1);
  EXPECT_EQ(ScalarOf("top.zero"), vpi1);
  EXPECT_EQ(ScalarOf("top.one"), vpiX);
  EXPECT_EQ(ScalarOf("top.x"), vpiZ);
  EXPECT_EQ(ScalarOf("top.z"), vpi1);
}

TEST_F(UnchangedValuePut, DISABLED_ANoChangeScalarLeavesTheValueAsItWas) {
  Run(kFourScalars);
  for (const char* name : {"top.zero", "top.one", "top.x", "top.z"}) {
    PutScalar(name, vpiNoChange);
  }
  EXPECT_EQ(ScalarOf("top.zero"), vpi0);
  EXPECT_EQ(ScalarOf("top.one"), vpi1);
  EXPECT_EQ(ScalarOf("top.x"), vpiX);
  EXPECT_EQ(ScalarOf("top.z"), vpiZ);
}

TEST_F(UnchangedValuePut, DISABLED_ANoChangeStrengthLeavesTheValueAsItWas) {
  Run(kFourScalars);
  for (const char* name : {"top.zero", "top.one", "top.x", "top.z"}) {
    PutStrength(name, vpiNoChange);
  }
  EXPECT_EQ(ScalarOf("top.zero"), vpi0);
  EXPECT_EQ(ScalarOf("top.one"), vpi1);
  EXPECT_EQ(ScalarOf("top.x"), vpiX);
  EXPECT_EQ(ScalarOf("top.z"), vpiZ);
}

}  // namespace
}  // namespace delta
