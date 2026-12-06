#pragma once

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <vector>

#include "fixture_vpi_run.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

using namespace delta;

class DelayObjectsOfARun : public VpiDesignRun {
 protected:
  static constexpr const char* kDelayObjects =
      "timeunit 1ns; timeprecision 1ns;\n"
      "primitive pass(output o, input i);\n"
      "  table 0 : 0; 1 : 1; endtable\n"
      "endprimitive\n"
      "interface bus; logic d; endinterface\n"
      "module drv(output o); endmodule\n"
      "module rcv(input i, input [1:0] v, bus b); endmodule\n"
      "module chk(input clk, input d);\n"
      "  specify $setuphold(posedge clk, d, 2, 4); endspecify\n"
      "endmodule\n"
      "module top(input a, output y, output z, output w, output v);\n"
      "  wire n1, n2, n3, n4, link; wire [1:0] pair; logic c, clk, d;\n"
      "  bus i();\n"
      "  and #(5, 9) g(n1, a, a);\n"
      "  nmos #(11, 22, 33) s(n2, a, c);\n"
      "  pass #(7, 8) u(n3, a);\n"
      "  assign #(3, 4) n4 = a;\n"
      "  assign y = a; assign z = a; assign w = a; assign v = a;\n"
      "  specify\n"
      "    specparam PATHPULSE$a$y = (4, 8);\n"
      "    specparam PATHPULSE$a$w = (4, 7);\n"
      "    specparam PATHPULSE$a$v = (4, 7);\n"
      "    (a => y) = 10;\n"
      "    (a => z) = (1, 2, 3, 4, 5, 6);\n"
      "    (a => w) = (11:12:13);\n"
      "    (a => v) = (11:12:13, 20:21:22);\n"
      "  endspecify\n"
      "  drv dv(.o(link));\n"
      "  rcv rv(.i(link), .v(pair), .b(i));\n"
      "  chk k(.clk(clk), .d(d));\n"
      "  initial $noop;\n"
      "endmodule\n";

  static constexpr std::size_t kPathToY = 0;
  static constexpr std::size_t kPathToZ = 1;
  static constexpr std::size_t kPathToW = 2;
  static constexpr std::size_t kPathToV = 3;

  void SetUp() override {
    VpiDesignRun::SetUp();
    Run(kDelayObjects);
  }

  static vpiHandle Gate() { return By("top.g"); }

  static vpiHandle Switch() { return By("top.s"); }

  static vpiHandle DelayedAssign() {
    const std::vector<vpiHandle> kAssigns = ObjectsOf(vpiContAssign, By("top"));
    return kAssigns.empty() ? nullptr : kAssigns.front();
  }

  static vpiHandle PathAt(std::size_t index) {
    const std::vector<vpiHandle> kPaths = ObjectsOf(vpiModPath, By("top"));
    return index < kPaths.size() ? kPaths[index] : nullptr;
  }

  static vpiHandle Check() {
    const std::vector<vpiHandle> kChecks = ObjectsOf(vpiTchk, By("top.k"));
    return kChecks.empty() ? nullptr : kChecks.front();
  }

  static vpiHandle ReceiverPort(const char* name) {
    return Named(vpiPort, By("top.rv"), name);
  }

  static vpiHandle InterModPath() {
    return vpi_handle_multi(vpiInterModPath, Named(vpiPort, By("top.dv"), "o"),
                            ReceiverPort("i"));
  }

  static std::size_t ElementsFor(int count, int mtm, int pulsere) {
    const int kEach = (mtm != 0 ? 3 : 1) * (pulsere != 0 ? 3 : 1);
    return static_cast<std::size_t>(count > 0 ? count * kEach : 0);
  }

  static std::vector<double> Reals(vpiHandle obj, int count, int mtm = 0,
                                   int pulsere = 0) {
    std::vector<s_vpi_time> da(ElementsFor(count, mtm, pulsere) + 1);
    s_vpi_delay delay = {};
    delay.da = da.data();
    delay.no_of_delays = count;
    delay.time_type = vpiScaledRealTime;
    delay.mtm_flag = mtm;
    delay.pulsere_flag = pulsere;
    vpi_get_delays(obj, &delay);
    da.pop_back();
    std::vector<double> reals;
    reals.reserve(da.size());
    for (const s_vpi_time& time : da) reals.push_back(time.real);
    return reals;
  }

  static PLI_INT32 ReadLevel(vpiHandle obj, int count) {
    std::vector<s_vpi_time> da(ElementsFor(count, 0, 0) + 1);
    s_vpi_delay delay = {};
    delay.da = da.data();
    delay.no_of_delays = count;
    delay.time_type = vpiScaledRealTime;
    vpi_get_delays(obj, &delay);
    const PLI_INT32 kLevel = vpi_chk_error(nullptr);
    return kLevel;
  }

  static PLI_INT32 PutReals(vpiHandle obj, const std::vector<double>& reals,
                            int count, int mtm = 0, int pulsere = 0) {
    std::vector<s_vpi_time> da(reals.size() + 1);
    for (std::size_t i = 0; i < reals.size(); ++i) {
      da[i].type = vpiScaledRealTime;
      da[i].real = reals[i];
    }
    s_vpi_delay delay = {};
    delay.da = da.data();
    delay.no_of_delays = count;
    delay.time_type = vpiScaledRealTime;
    delay.mtm_flag = mtm;
    delay.pulsere_flag = pulsere;
    vpi_put_delays(obj, &delay);
    const PLI_INT32 kLevel = vpi_chk_error(nullptr);
    return kLevel;
  }
};

inline std::vector<uint32_t>& ContAssignDelaysRead() {
  static std::vector<uint32_t> read;
  return read;
}

inline PLI_INT32 ReadAndPutContAssignDelays(PLI_BYTE8*) {
  vpiHandle it =
      vpi_iterate(vpiContAssign, vpi_handle_by_name(VpiText("top"), nullptr));
  vpiHandle ca = it != nullptr ? vpi_scan(it) : nullptr;
  if (it != nullptr) vpi_release_handle(it);
  s_vpi_time times[2] = {};
  s_vpi_delay delay = {};
  delay.da = times;
  delay.no_of_delays = 2;
  delay.time_type = vpiSimTime;
  vpi_get_delays(ca, &delay);
  ContAssignDelaysRead() = {times[0].low, times[1].low};
  times[0].low = 5;
  times[1].low = 6;
  vpi_put_delays(ca, &delay);
  return 0;
}

class ContAssignDelaysOfARun : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    s_vpi_systf_data data = {};
    data.type = vpiSysTask;
    data.tfname = VpiText("$delays");
    data.calltf = &ReadAndPutContAssignDelays;
    ASSERT_NE(vpi_register_systf(&data), nullptr);
    Run("module top; timeunit 1ns; timeprecision 1ns; logic a = 0; wire y; int "
        "rose, fell;\n"
        "  assign #(3, 4) y = a;\n"
        "  always @(y) if (y === 1'b1) rose = $time; else fell = $time;\n"
        "  initial begin #1 $delays; #9 a = 1; #10 a = 0; #10; end\n"
        "endmodule\n");
  }
};
