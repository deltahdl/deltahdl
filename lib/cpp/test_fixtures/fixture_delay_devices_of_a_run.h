#pragma once

#include <gtest/gtest.h>

#include <algorithm>
#include <fstream>
#include <ios>
#include <string>
#include <vector>

#include "fixture_vpi_run.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {

inline vpiHandle DeviceOfKindOnNet(const char* name, int kind) {
  vpiHandle net = vpi_handle_by_name(VpiText(name), nullptr);
  vpiHandle it = net == nullptr ? nullptr : vpi_iterate(vpiLoad, net);
  if (it == nullptr) return nullptr;
  while (vpiHandle load = vpi_scan(it)) {
    if (vpi_get(vpiType, load) != vpiDelayTerm) continue;
    vpiHandle device = vpi_handle(vpiDelayDevice, load);
    if (vpi_get(vpiDelayType, device) == kind) return device;
  }
  return nullptr;
}

inline int TermScalar(vpiHandle device, int relation) {
  s_vpi_value value = {};
  value.format = vpiScalarVal;
  vpi_get_value(vpi_handle(relation, device), &value);
  return value.value.scalar;
}

inline int g_in_term_mid_delay = -1;

inline int g_out_term_mid_delay = -1;

inline const char* g_peeked_net = nullptr;

inline int g_peeked_kind = vpiModPathDelay;

inline PLI_INT32 PeekDelayTermsCalltf(PLI_BYTE8*) {
  vpiHandle device = DeviceOfKindOnNet(g_peeked_net, g_peeked_kind);
  if (device == nullptr) return 0;
  g_in_term_mid_delay = TermScalar(device, vpiInTerm);
  g_out_term_mid_delay = TermScalar(device, vpiOutTerm);
  return 0;
}

inline void RegisterPeek(const char* net, int kind = vpiModPathDelay) {
  g_in_term_mid_delay = -1;
  g_out_term_mid_delay = -1;
  g_peeked_net = net;
  g_peeked_kind = kind;
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$peek");
  data.calltf = &PeekDelayTermsCalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
}

inline void PutRiseAndFall(vpiHandle obj, PLI_UINT32 rise, PLI_UINT32 fall) {
  s_vpi_time times[2] = {};
  times[0].type = vpiSimTime;
  times[0].low = rise;
  times[1].type = vpiSimTime;
  times[1].low = fall;
  s_vpi_delay delay = {};
  delay.da = times;
  delay.no_of_delays = 2;
  delay.time_type = vpiSimTime;
  vpi_put_delays(obj, &delay);
}

class DelayDevicesOfARun : public VpiDesignRun {
 protected:
  void RunACellWithAPath() {
    Run("module m(input a, output y);\n"
        "  buf g(y, a);\n"
        "  specify (a => y) = 3; endspecify\n"
        "endmodule\n"
        "module top; wire p, q; m u(p, q); endmodule\n");
  }

  static std::vector<vpiHandle> TermsOf(int type, vpiHandle ref) {
    std::vector<vpiHandle> terms = ObjectsOf(type, ref);
    std::erase_if(
        terms, [](vpiHandle h) { return vpi_get(vpiType, h) != vpiDelayTerm; });
    return terms;
  }

  static bool HoldsObject(const std::vector<vpiHandle>& objects, vpiHandle h) {
    return std::ranges::any_of(
        objects, [h](vpiHandle o) { return VpiObjectOf(o) == VpiObjectOf(h); });
  }
};

inline vpiHandle PortNamed(const char* module, const char* name) {
  vpiHandle it =
      vpi_iterate(vpiPort, vpi_handle_by_name(VpiText(module), nullptr));
  if (it == nullptr) return nullptr;
  while (vpiHandle port = vpi_scan(it)) {
    if (std::string(vpi_get_str(vpiName, port)) == name) return port;
  }
  return nullptr;
}

inline vpiHandle IntermodulePathOfTop() {
  return vpi_handle_multi(vpiInterModPath, PortNamed("top.d", "o"),
                          PortNamed("top.r", "i"));
}

inline int g_put_kind = vpiInterModPathDelay;

inline PLI_INT32 PutADelayCalltf(PLI_BYTE8*) {
  vpiHandle target = g_put_kind == vpiInterModPathDelay
                         ? IntermodulePathOfTop()
                         : PortNamed("top.r", "i");
  if (target != nullptr) PutRiseAndFall(target, 3, 3);
  return 0;
}

inline void RegisterPut(int kind) {
  g_put_kind = kind;
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$putdelay");
  data.calltf = &PutADelayCalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
}

inline std::string WriteSdf(const std::string& name,
                            const std::string& entries) {
  const std::string kPath = "/tmp/delta_c37_45_" + name + ".sdf";
  std::ofstream out(kPath, std::ios::trunc);
  out << "(DELAYFILE (CELL (CELLTYPE \"top\") (INSTANCE top) (DELAY "
         "(ABSOLUTE "
      << entries << "))))";
  return kPath;
}

struct DeviceSource {
  const char* name;
  int kind;
  const char* net;
  bool annotated;
};

inline std::string DeviceDesign(const DeviceSource& source) {
  const std::string kStart =
      source.annotated
          ? std::string("$sdf_annotate(\"") +
                WriteSdf(source.name, source.kind == vpiInterModPathDelay
                                          ? "(INTERCONNECT d/o r/i (3))"
                                          : "(PORT r/i (3))") +
                "\");"
          : std::string("$putdelay;");
  return "module drv(input a, output o); assign o = a; endmodule\n"
         "module rcv(input i); endmodule\n"
         "module top;\n"
         "  logic p = 0; wire w; drv d(p, w); rcv r(w);\n"
         "  initial begin " +
         kStart +
         " #10 p = 1; #1 $peek; end\n"
         "endmodule\n";
}

inline void ExpectTheInputTermChangedBeforeTheDelay() {
  EXPECT_EQ(g_in_term_mid_delay, vpi1);
}

inline void ExpectTheOutputTermHeldUntilAfterTheDelay(vpiHandle device) {
  EXPECT_EQ(g_out_term_mid_delay, vpi0);
  ASSERT_NE(device, nullptr);
  EXPECT_EQ(TermScalar(device, vpiInTerm), vpi1);
  EXPECT_EQ(TermScalar(device, vpiOutTerm), vpi1);
}

class EveryDeviceKind : public DelayDevicesOfARun,
                        public ::testing::WithParamInterface<DeviceSource> {
 protected:
  vpiHandle RunAndFindDevice() {
    RegisterPut(GetParam().kind);
    RegisterPeek(GetParam().net, GetParam().kind);
    Run(DeviceDesign(GetParam()));
    return DeviceOfKindOnNet(GetParam().net, GetParam().kind);
  }

  static std::vector<vpiHandle> NetObjectsBesideDevices(int relation,
                                                        vpiHandle net) {
    std::vector<vpiHandle> objects = ObjectsOf(relation, net);
    std::erase_if(objects, [](vpiHandle h) {
      return vpi_get(vpiType, h) == vpiDelayTerm;
    });
    return objects;
  }

  static bool SameObjects(const std::vector<vpiHandle>& a,
                          const std::vector<vpiHandle>& b) {
    return a.size() == b.size() && std::ranges::all_of(a, [&](vpiHandle h) {
             return HoldsObject(b, h);
           });
  }

  void ExpectADeviceToReachBothTermsOnItsNet() {
    vpiHandle device = RunAndFindDevice();
    ASSERT_NE(device, nullptr);
    vpiHandle net = By(GetParam().net);
    vpiHandle in_term = vpi_handle(vpiInTerm, device);
    vpiHandle out_term = vpi_handle(vpiOutTerm, device);
    ASSERT_NE(in_term, nullptr);
    ASSERT_NE(out_term, nullptr);
    EXPECT_EQ(vpi_get(vpiType, in_term), vpiDelayTerm);
    EXPECT_EQ(vpi_get(vpiType, out_term), vpiDelayTerm);
    EXPECT_TRUE(HoldsObject(TermsOf(vpiLoad, net), in_term));
    EXPECT_TRUE(HoldsObject(TermsOf(vpiDriver, net), out_term));
  }

  void ExpectEachTermToReportItsDevicesKind() {
    vpiHandle device = RunAndFindDevice();
    ASSERT_NE(device, nullptr);
    EXPECT_EQ(vpi_get(vpiDelayType, vpi_handle(vpiInTerm, device)),
              GetParam().kind);
    EXPECT_EQ(vpi_get(vpiDelayType, vpi_handle(vpiOutTerm, device)),
              GetParam().kind);
  }

  void ExpectTheOutputTermToReachItsDevice() {
    vpiHandle device = RunAndFindDevice();
    ASSERT_NE(device, nullptr);
    EXPECT_EQ(
        VpiObjectOf(vpi_handle(vpiDelayDevice, vpi_handle(vpiOutTerm, device))),
        VpiObjectOf(device));
  }

  void ExpectTheTermsToIterateTheDriversAndLoadsOfTheirNet() {
    vpiHandle device = RunAndFindDevice();
    ASSERT_NE(device, nullptr);
    vpiHandle net = By(GetParam().net);
    vpiHandle in_term = vpi_handle(vpiInTerm, device);
    vpiHandle out_term = vpi_handle(vpiOutTerm, device);
    const std::vector<vpiHandle> kNetDrivers =
        NetObjectsBesideDevices(vpiDriver, net);
    const std::vector<vpiHandle> kNetLoads =
        NetObjectsBesideDevices(vpiLoad, net);
    EXPECT_FALSE(kNetDrivers.empty());
    EXPECT_TRUE(
        SameObjects(NetObjectsBesideDevices(vpiDriver, in_term), kNetDrivers));
    EXPECT_TRUE(
        SameObjects(NetObjectsBesideDevices(vpiLoad, out_term), kNetLoads));
    EXPECT_FALSE(HoldsObject(ObjectsOf(vpiDriver, in_term), out_term));
    EXPECT_FALSE(HoldsObject(ObjectsOf(vpiLoad, out_term), in_term));
  }
};

inline std::string DeviceSourceName(
    const ::testing::TestParamInfo<DeviceSource>& info) {
  return info.param.name;
}

inline constexpr DeviceSource kPutIntermodulePath{
    "PutIntermodulePath", vpiInterModPathDelay, "top.w", false};

inline constexpr DeviceSource kPutInputPort{"PutInputPort", vpiMIPDelay,
                                            "top.r.i", false};

inline constexpr DeviceSource kAnnotatedInterconnect{
    "AnnotatedInterconnect", vpiInterModPathDelay, "top.w", true};

inline constexpr DeviceSource kAnnotatedPort{"AnnotatedPort", vpiMIPDelay,
                                             "top.r.i", true};

}  // namespace delta
