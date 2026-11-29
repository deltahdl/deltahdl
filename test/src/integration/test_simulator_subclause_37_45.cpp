#include <gtest/gtest.h>

#include <string>

#include "fixture_delay_devices_of_a_run.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

std::string WriteInterconnectAndPortSdf() {
  return WriteSdf("devices", "(INTERCONNECT u1/o u2/i (10)) (PORT u2/i (5))");
}

std::string ModuleOf(vpiHandle device) {
  vpiHandle module = vpi_handle(vpiModule, device);
  return module == nullptr ? "" : vpi_get_str(vpiFullName, module);
}

TEST_F(DelayDevicesOfARun, AnAnnotatedInterconnectAndPortPlaceDevices) {
  Run("module drv(output o); assign o = 1'b1; endmodule\n"
      "module rcv(input i); endmodule\n"
      "module top; wire w; drv u1(w); rcv u2(w);\n"
      "  initial #1 $sdf_annotate(\"" +
      WriteInterconnectAndPortSdf() +
      "\");\n"
      "endmodule\n");
  vpiHandle path_device = DeviceOfKindOnNet("top.w", vpiInterModPathDelay);
  ASSERT_NE(path_device, nullptr);
  EXPECT_EQ(ModuleOf(path_device), "top");
  vpiHandle port_device = DeviceOfKindOnNet("top.u2.i", vpiMIPDelay);
  ASSERT_NE(port_device, nullptr);
  EXPECT_EQ(ModuleOf(port_device), "top.u2");
}

class EveryAnnotatedDeviceKind : public EveryDeviceKind {};

class AnnotatedIntermodulePathDevices : public EveryDeviceKind {};

class AnnotatedInputPortDevices : public EveryDeviceKind {};

TEST_P(EveryAnnotatedDeviceKind, ADeviceReachesBothTermsOnItsNet) {
  ExpectADeviceToReachBothTermsOnItsNet();
}

TEST_P(EveryAnnotatedDeviceKind, EachTermReportsItsDevicesKind) {
  ExpectEachTermToReportItsDevicesKind();
}

TEST_P(EveryAnnotatedDeviceKind, TheOutputTermReachesItsDevice) {
  ExpectTheOutputTermToReachItsDevice();
}

TEST_P(EveryAnnotatedDeviceKind,
       DISABLED_TheTermsIterateTheDriversAndLoadsOfTheirNet) {
  ExpectTheTermsToIterateTheDriversAndLoadsOfTheirNet();
}

INSTANTIATE_TEST_SUITE_P(PlacedByAnAnnotation, EveryAnnotatedDeviceKind,
                         ::testing::Values(kAnnotatedInterconnect,
                                           kAnnotatedPort),
                         DeviceSourceName);

TEST_P(AnnotatedIntermodulePathDevices, TheInputTermChangesBeforeTheDelay) {
  RunAndFindDevice();
  ExpectTheInputTermChangedBeforeTheDelay();
}

TEST_P(AnnotatedIntermodulePathDevices,
       DISABLED_TheOutputTermChangesOnlyAfterTheDelay) {
  ExpectTheOutputTermHeldUntilAfterTheDelay(RunAndFindDevice());
}

INSTANTIATE_TEST_SUITE_P(PlacedByAnAnnotation, AnnotatedIntermodulePathDevices,
                         ::testing::Values(kAnnotatedInterconnect),
                         DeviceSourceName);

TEST_P(AnnotatedInputPortDevices, DISABLED_TheInputTermChangesBeforeTheDelay) {
  RunAndFindDevice();
  ExpectTheInputTermChangedBeforeTheDelay();
}

TEST_P(AnnotatedInputPortDevices, TheOutputTermChangesOnlyAfterTheDelay) {
  ExpectTheOutputTermHeldUntilAfterTheDelay(RunAndFindDevice());
}

INSTANTIATE_TEST_SUITE_P(PlacedByAnAnnotation, AnnotatedInputPortDevices,
                         ::testing::Values(kAnnotatedPort), DeviceSourceName);

}  // namespace
}  // namespace delta
