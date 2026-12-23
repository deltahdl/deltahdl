#include <gtest/gtest.h>

#include <algorithm>
#include <string>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "fixture_delay_devices_of_a_run.h"
#include "fixture_sdf_files.h"
#include "simulator/variable.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class DelayTerminals : public ::testing::Test {
 protected:
  VpiContext ctx_;
  VpiContextInstallation installed_{ctx_};
};

TEST_F(DelayTerminals, InAndOutTermsAreReached) {
  VpiObject in_term;
  in_term.type = vpiDelayTerm;
  VpiObject out_term;
  out_term.type = vpiDelayTerm;

  VpiObject device;
  device.type = vpiDelayDevice;
  device.in_term = &in_term;
  device.out_term = &out_term;

  VpiHandle reached_in =
      VpiObjectOf(vpi_handle(vpiInTerm, VpiHandleOf(&device)));
  VpiHandle reached_out =
      VpiObjectOf(vpi_handle(vpiOutTerm, VpiHandleOf(&device)));
  EXPECT_EQ(reached_in, &in_term);
  EXPECT_EQ(reached_out, &out_term);

  EXPECT_EQ(vpi_get(vpiType, VpiHandleOf(reached_in)), vpiDelayTerm);
  EXPECT_EQ(vpi_get(vpiType, VpiHandleOf(reached_out)), vpiDelayTerm);
}

TEST_F(DelayTerminals, TermRelationsAreNullWhenAbsent) {
  VpiObject device;
  device.type = vpiDelayDevice;

  EXPECT_EQ(vpi_handle(vpiInTerm, VpiHandleOf(&device)), nullptr);
  EXPECT_EQ(vpi_handle(vpiOutTerm, VpiHandleOf(&device)), nullptr);
}

TEST_F(DelayTerminals, TermRelationsApplyOnlyToDelayDevices) {
  VpiObject stray_term;
  stray_term.type = vpiDelayTerm;

  VpiObject not_a_device;
  not_a_device.type = vpiModule;
  not_a_device.children = {&stray_term};
  not_a_device.in_term = &stray_term;
  not_a_device.out_term = &stray_term;

  EXPECT_EQ(vpi_handle(vpiInTerm, VpiHandleOf(&not_a_device)), nullptr);
  EXPECT_EQ(vpi_handle(vpiOutTerm, VpiHandleOf(&not_a_device)), nullptr);
}

TEST_F(DelayTerminals, DelayTypeIsReported) {
  VpiObject device;
  device.type = vpiDelayDevice;
  device.delay_type = 3;
  EXPECT_EQ(vpi_get(vpiDelayType, VpiHandleOf(&device)), 3);

  VpiObject term;
  term.type = vpiDelayTerm;
  term.delay_type = 5;
  EXPECT_EQ(vpi_get(vpiDelayType, VpiHandleOf(&term)), 5);

  VpiObject other;
  other.type = vpiModule;
  EXPECT_EQ(vpi_get(vpiDelayType, VpiHandleOf(&other)), 0);
}

TEST_F(DelayTerminals, ModuleRelationReachesEnclosingModule) {
  VpiObject module_scope;
  module_scope.type = vpiModule;

  VpiObject device;
  device.type = vpiDelayDevice;
  device.parent = &module_scope;
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiModule, VpiHandleOf(&device))),
            &module_scope);

  VpiObject orphan;
  orphan.type = vpiDelayDevice;
  EXPECT_EQ(vpi_handle(vpiModule, VpiHandleOf(&orphan)), nullptr);
}

TEST_F(DelayTerminals, DriverFromATerminalReachesTheNetDriverKinds) {
  VpiObject prim_term;
  prim_term.type = vpiPrimTerm;
  prim_term.direction = vpiOutput;
  VpiObject assign_stmt;
  assign_stmt.type = vpiAssignStmt;

  VpiObject in_term;
  in_term.type = vpiDelayTerm;
  in_term.children = {&prim_term, &assign_stmt};

  vpiHandle itr = vpi_iterate(vpiDriver, VpiHandleOf(&in_term));
  ASSERT_NE(itr, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_scan(itr)), &prim_term);
  EXPECT_EQ(vpi_scan(itr), nullptr);
}

TEST_F(DelayTerminals, LoadFromATerminalReachesTheNetLoadKinds) {
  VpiObject assign_stmt;
  assign_stmt.type = vpiAssignStmt;
  VpiObject port;
  port.type = vpiPort;

  VpiObject out_term;
  out_term.type = vpiDelayTerm;
  out_term.children = {&assign_stmt, &port};

  vpiHandle itr = vpi_iterate(vpiLoad, VpiHandleOf(&out_term));
  ASSERT_NE(itr, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_scan(itr)), &assign_stmt);
  EXPECT_EQ(vpi_scan(itr), nullptr);
}

TEST_F(DelayTerminals, AnInputTermOnANetWithNoRunNetReadsTheNet) {
  Arena arena;
  Variable storage;
  storage.value = MakeLogic4VecVal(arena, 1, 1);
  VpiObject net;
  net.type = vpiNet;
  net.var = &storage;
  VpiObject device;
  device.type = vpiDelayDevice;
  VpiObject in_term;
  in_term.type = vpiDelayTerm;
  in_term.parent = &device;
  in_term.term_net = &net;
  device.in_term = &in_term;

  s_vpi_value value = {};
  value.format = vpiIntVal;
  vpi_get_value(VpiHandleOf(&in_term), &value);
  EXPECT_EQ(value.value.integer, 1);
}

TEST_F(DelayDevicesOfARun, AModulePathPlacesADeviceOnItsOutputNet) {
  RunACellWithAPath();
  vpiHandle y = By("top.u.y");
  ASSERT_NE(y, nullptr);
  const std::vector<vpiHandle> kLoadTerms = TermsOf(vpiLoad, y);
  ASSERT_EQ(kLoadTerms.size(), 1u);
  vpiHandle device = vpi_handle(vpiDelayDevice, kLoadTerms[0]);
  ASSERT_NE(device, nullptr);
  EXPECT_EQ(vpi_get(vpiType, device), vpiDelayDevice);
  EXPECT_EQ(vpi_get(vpiDelayType, device), vpiModPathDelay);
  EXPECT_EQ(vpi_get(vpiDelayType, kLoadTerms[0]), vpiModPathDelay);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiInTerm, device)),
            VpiObjectOf(kLoadTerms[0]));
  vpiHandle module = vpi_handle(vpiModule, device);
  ASSERT_NE(module, nullptr);
  EXPECT_EQ(std::string(vpi_get_str(vpiFullName, module)), "top.u");

  const std::vector<vpiHandle> kDriverTerms = TermsOf(vpiDriver, y);
  ASSERT_EQ(kDriverTerms.size(), 1u);
  EXPECT_EQ(VpiObjectOf(vpi_handle(vpiOutTerm, device)),
            VpiObjectOf(kDriverTerms[0]));
}

TEST_F(DelayDevicesOfARun, ATermReachesTheNetsDriversOrLoadsLessItsDevice) {
  RunACellWithAPath();
  vpiHandle y = By("top.u.y");
  ASSERT_NE(y, nullptr);
  const std::vector<vpiHandle> kLoadTerms = TermsOf(vpiLoad, y);
  ASSERT_EQ(kLoadTerms.size(), 1u);
  vpiHandle device = vpi_handle(vpiDelayDevice, kLoadTerms[0]);
  ASSERT_NE(device, nullptr);
  vpiHandle in_term = vpi_handle(vpiInTerm, device);
  vpiHandle out_term = vpi_handle(vpiOutTerm, device);

  const std::vector<int> kInDrivers = KindsOf(vpiDriver, in_term);
  EXPECT_NE(std::ranges::find(kInDrivers, vpiPrimTerm), kInDrivers.end());
  EXPECT_FALSE(HoldsObject(ObjectsOf(vpiDriver, in_term), out_term));
  EXPECT_FALSE(HoldsObject(ObjectsOf(vpiLoad, out_term), in_term));
}

TEST_F(DelayDevicesOfARun, AModuleIteratesNoDelayDevice) {
  RunACellWithAPath();
  vpiHandle u = By("top.u");
  ASSERT_NE(u, nullptr);
  EXPECT_EQ(vpi_iterate(vpiDelayDevice, u), nullptr);
}

TEST_F(DelayDevicesOfARun, NoPathPlacesNoDevice) {
  Run("module m(input a, output y); buf g(y, a); endmodule\n"
      "module top; wire p, q; m u(p, q); endmodule\n");
  vpiHandle y = By("top.u.y");
  ASSERT_NE(y, nullptr);
  EXPECT_TRUE(TermsOf(vpiLoad, y).empty());
  EXPECT_TRUE(TermsOf(vpiDriver, y).empty());
}

TEST_F(DelayDevicesOfARun, APathIntoAVariablePlacesNoDevice) {
  Run("module m(input a, output reg y);\n"
      "  always @(a) y = a;\n"
      "  specify (a => y) = 3; endspecify\n"
      "endmodule\n"
      "module top; wire p, q; m u(p, q); endmodule\n");
  vpiHandle u = By("top.u");
  ASSERT_NE(u, nullptr);
  EXPECT_NE(vpi_iterate(vpiModPath, u), nullptr);
  vpiHandle q = By("top.q");
  ASSERT_NE(q, nullptr);
  EXPECT_TRUE(TermsOf(vpiLoad, q).empty());
  EXPECT_TRUE(TermsOf(vpiDriver, q).empty());
}

TEST_F(DelayDevicesOfARun, APutOnAnIntermodulePathPlacesADevice) {
  Run("module drv(output o); assign o = 1'b1; endmodule\n"
      "module rcv(input i); endmodule\n"
      "module top; wire w; drv d(w); rcv r(w); endmodule\n");
  vpiHandle from = Named(vpiPort, By("top.d"), "o");
  vpiHandle to = Named(vpiPort, By("top.r"), "i");
  ASSERT_NE(from, nullptr);
  ASSERT_NE(to, nullptr);
  vpiHandle path = vpi_handle_multi(vpiInterModPath, from, to);
  ASSERT_NE(path, nullptr);
  vpiHandle w = By("top.w");
  ASSERT_NE(w, nullptr);
  EXPECT_TRUE(TermsOf(vpiLoad, w).empty());

  PutRiseAndFall(path, 4, 6);
  PutRiseAndFall(path, 4, 6);

  const std::vector<vpiHandle> kLoadTerms = TermsOf(vpiLoad, w);
  ASSERT_EQ(kLoadTerms.size(), 1u);
  vpiHandle device = vpi_handle(vpiDelayDevice, kLoadTerms[0]);
  ASSERT_NE(device, nullptr);
  EXPECT_EQ(vpi_get(vpiDelayType, device), vpiInterModPathDelay);
  vpiHandle module = vpi_handle(vpiModule, device);
  ASSERT_NE(module, nullptr);
  EXPECT_EQ(std::string(vpi_get_str(vpiFullName, module)), "top");
  EXPECT_EQ(TermsOf(vpiDriver, w).size(), 1u);
}

TEST_F(DelayDevicesOfARun, APutOnAnInputPortPlacesADevice) {
  Run("module rcv(input i); endmodule\n"
      "module top; wire w; rcv r(w); endmodule\n");
  vpiHandle port = Named(vpiPort, By("top.r"), "i");
  ASSERT_NE(port, nullptr);
  vpiHandle i = By("top.r.i");
  ASSERT_NE(i, nullptr);
  EXPECT_TRUE(TermsOf(vpiLoad, i).empty());

  PutRiseAndFall(port, 4, 6);
  PutRiseAndFall(port, 4, 6);

  const std::vector<vpiHandle> kLoadTerms = TermsOf(vpiLoad, i);
  ASSERT_EQ(kLoadTerms.size(), 1u);
  vpiHandle device = vpi_handle(vpiDelayDevice, kLoadTerms[0]);
  ASSERT_NE(device, nullptr);
  EXPECT_EQ(vpi_get(vpiDelayType, device), vpiMIPDelay);
  vpiHandle module = vpi_handle(vpiModule, device);
  ASSERT_NE(module, nullptr);
  EXPECT_EQ(std::string(vpi_get_str(vpiFullName, module)), "top.r");
  EXPECT_EQ(TermsOf(vpiDriver, i).size(), 1u);
  EXPECT_TRUE(TermsOf(vpiLocalLoad, By("top.w")).empty());
}

TEST_F(DelayDevicesOfARun, APutOnAPortIntoAVariablePlacesNoDevice) {
  Run("module rcv(input var logic i); endmodule\n"
      "module top; logic w; rcv r(w); endmodule\n");
  vpiHandle port = Named(vpiPort, By("top.r"), "i");
  ASSERT_NE(port, nullptr);
  s_vpi_time times[2] = {};
  s_vpi_delay delay = {};
  delay.da = times;
  delay.no_of_delays = 2;
  delay.time_type = vpiSimTime;
  vpi_put_delays(port, &delay);
  EXPECT_EQ(DeviceOfKindOnNet("top.r.i", vpiMIPDelay), nullptr);
  EXPECT_EQ(DeviceOfKindOnNet("top.w", vpiMIPDelay), nullptr);
}

TEST_F(DelayDevicesOfARun, TheInputTermChangesBeforeTheDelayAndTheOutputAfter) {
  RegisterPeek("top.u.y");
  Run("module m(input a, output y); timeunit 1ns; timeprecision 1ns;\n"
      "  assign y = a;\n"
      "  specify (a => y) = 3; endspecify\n"
      "endmodule\n"
      "module top; timeunit 1ns; timeprecision 1ns;\n"
      "  logic p = 0; wire q; m u(p, q);\n"
      "  initial begin #10 p = 1; #1 $peek; end\n"
      "endmodule\n");
  EXPECT_EQ(g_in_term_mid_delay, vpi1);
  EXPECT_NE(g_out_term_mid_delay, vpi1);
  vpiHandle device = DeviceOfKindOnNet("top.u.y", vpiModPathDelay);
  ASSERT_NE(device, nullptr);
  EXPECT_EQ(TermScalar(device, vpiInTerm), vpi1);
  EXPECT_EQ(TermScalar(device, vpiOutTerm), vpi1);
}

TEST_F(DelayDevicesOfARun, ATopModulesOutputTermReadsItsOwnNet) {
  RegisterPeek("top.y");
  Run("module top(input a, output y); timeunit 1ns; timeprecision 1ns;\n"
      "  assign y = a;\n"
      "  specify (a => y) = 3; endspecify\n"
      "  initial begin #10 force a = 1; #1 $peek; end\n"
      "endmodule\n");
  EXPECT_EQ(g_in_term_mid_delay, vpi1);
  EXPECT_NE(g_out_term_mid_delay, vpi1);
  vpiHandle device = DeviceOfKindOnNet("top.y", vpiModPathDelay);
  ASSERT_NE(device, nullptr);
  EXPECT_EQ(TermScalar(device, vpiInTerm), vpi1);
  EXPECT_EQ(TermScalar(device, vpiOutTerm), vpi1);
}

TEST_F(DelayDevicesOfARun, AnUnannotatedDesignHoldsNoSdfDevice) {
  Run("module drv(output o); assign o = 1'b1; endmodule\n"
      "module rcv(input i); endmodule\n"
      "module top; wire w; drv u1(w); rcv u2(w); endmodule\n");
  EXPECT_EQ(DeviceOfKindOnNet("top.w", vpiInterModPathDelay), nullptr);
  EXPECT_EQ(DeviceOfKindOnNet("top.u2.i", vpiMIPDelay), nullptr);
}

TEST_F(DelayDevicesOfARun, AModulePathsOutputTermReachesItsDevice) {
  RunACellWithAPath();
  vpiHandle device = DeviceOfKindOnNet("top.u.y", vpiModPathDelay);
  ASSERT_NE(device, nullptr);
  EXPECT_EQ(
      VpiObjectOf(vpi_handle(vpiDelayDevice, vpi_handle(vpiOutTerm, device))),
      VpiObjectOf(device));
}

TEST_F(DelayDevicesOfARun,
       DISABLED_AnObjectWithoutADelayTypeReportsItUndefined) {
  RunACellWithAPath();
  vpiHandle u = By("top.u");
  ASSERT_NE(u, nullptr);
  EXPECT_EQ(vpi_get(vpiDelayType, u), vpiUndefined);
  vpiHandle device = DeviceOfKindOnNet("top.u.y", vpiModPathDelay);
  ASSERT_NE(device, nullptr);
  EXPECT_EQ(vpi_get(vpiDelayType, device), vpiModPathDelay);
}

TEST_F(DelayDevicesOfARun, EachAnnotatedSourceAndLoadPairHasItsOwnDevice) {
  SdfFilesInMemory files;
  files.texts["pads.sdf"] =
      "(DELAYFILE (CELL (CELLTYPE \"top\") (INSTANCE top) (DELAY (ABSOLUTE "
      "(INTERCONNECT u1/p u3/p (10)) (INTERCONNECT u2/p u1/p (4)) "
      "(PORT u4/i (5))))))";
  files.ServeTo(f_.ctx);
  Run("module pad(inout p); endmodule\n"
      "module rcv(input j, input i); endmodule\n"
      "module top; wire w, x; pad u1(w); pad u2(w); pad u3(w); rcv u4(x, w);\n"
      "  initial #1 $sdf_annotate(\"pads.sdf\");\n"
      "endmodule\n");
  std::vector<vpiHandle> terms = TermsOf(vpiLoad, By("top.w"));
  ASSERT_EQ(terms.size(), 3u);
  vpiHandle port_device = DeviceOfKindOnNet("top.u4.i", vpiMIPDelay);
  ASSERT_NE(port_device, nullptr);
  EXPECT_TRUE(HoldsObject(terms, vpi_handle(vpiInTerm, port_device)));
  std::erase_if(terms, [](vpiHandle term) {
    return vpi_get(vpiDelayType, term) != vpiInterModPathDelay;
  });
  ASSERT_EQ(terms.size(), 2u);
  EXPECT_NE(VpiObjectOf(vpi_handle(vpiDelayDevice, terms[0])),
            VpiObjectOf(vpi_handle(vpiDelayDevice, terms[1])));
  vpiHandle module = vpi_handle(vpiModule, port_device);
  ASSERT_NE(module, nullptr);
  EXPECT_EQ(std::string(vpi_get_str(vpiFullName, module)), "top.u4");
}

class EveryPutDeviceKind : public EveryDeviceKind {};

class PutIntermodulePathDevices : public EveryDeviceKind {};

class PutInputPortDevices : public EveryDeviceKind {};

TEST_P(EveryPutDeviceKind, ADeviceReachesBothTermsOnItsNet) {
  ExpectADeviceToReachBothTermsOnItsNet();
}

TEST_P(EveryPutDeviceKind, EachTermReportsItsDevicesKind) {
  ExpectEachTermToReportItsDevicesKind();
}

TEST_P(EveryPutDeviceKind, TheOutputTermReachesItsDevice) {
  ExpectTheOutputTermToReachItsDevice();
}

TEST_P(EveryPutDeviceKind,
       DISABLED_TheTermsIterateTheDriversAndLoadsOfTheirNet) {
  ExpectTheTermsToIterateTheDriversAndLoadsOfTheirNet();
}

INSTANTIATE_TEST_SUITE_P(PlacedByAPut, EveryPutDeviceKind,
                         ::testing::Values(kPutIntermodulePath, kPutInputPort),
                         DeviceSourceName);

TEST_P(PutIntermodulePathDevices, TheInputTermChangesBeforeTheDelay) {
  RunAndFindDevice();
  ExpectTheInputTermChangedBeforeTheDelay();
}

TEST_P(PutIntermodulePathDevices,
       DISABLED_TheOutputTermChangesOnlyAfterTheDelay) {
  ExpectTheOutputTermHeldUntilAfterTheDelay(RunAndFindDevice());
}

INSTANTIATE_TEST_SUITE_P(PlacedByAPut, PutIntermodulePathDevices,
                         ::testing::Values(kPutIntermodulePath),
                         DeviceSourceName);

TEST_P(PutInputPortDevices, DISABLED_TheInputTermChangesBeforeTheDelay) {
  RunAndFindDevice();
  ExpectTheInputTermChangedBeforeTheDelay();
}

TEST_P(PutInputPortDevices, TheOutputTermChangesOnlyAfterTheDelay) {
  ExpectTheOutputTermHeldUntilAfterTheDelay(RunAndFindDevice());
}

INSTANTIATE_TEST_SUITE_P(PlacedByAPut, PutInputPortDevices,
                         ::testing::Values(kPutInputPort), DeviceSourceName);

}  // namespace
}  // namespace delta
