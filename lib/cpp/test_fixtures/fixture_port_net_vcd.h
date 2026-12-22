#pragma once

#include <string>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "fixture_memory_vcd.h"
#include "helpers_text_section.h"
#include "parser/ast_type.h"
#include "simulator/net.h"
#include "simulator/vcd_writer.h"

using namespace delta;

struct PortDriver {
  std::string_view bits;
  std::string_view instance;
  Strength strength = Strength::kStrong;
};

struct PortNetVcd : MemoryVcd {
  Net net;
  Net source;

  PortNetVcd() {
    vcd.SetExtended();
    vcd.SetExtendedPortNodes();
  }

  void Drive(Net& driven, const PortDriver& driver) {
    if (driven.resolved == nullptr) driven.resolved = Holding(driver.bits);
    driven.drivers.push_back(Bits(driver.bits));
    driven.driver_strengths.push_back({driver.strength, driver.strength});
    driven.driver_origins.push_back(driver.instance);
  }

  std::string Record(const VcdSignalSpec& port) {
    vcd.RegisterSignal(port);
    return TextBetween(Added([](VcdWriter& w) { w.DumpAll(); }), "\np",
                       " <0\n");
  }

  std::string RecordOfNet(Direction direction) {
    if (net.resolved == nullptr) net.resolved = Holding("z");
    net.Resolve(arena);
    VcdSignalSpec port;
    port.name = "u.p";
    port.width = net.resolved->value.width;
    port.var = net.resolved;
    port.net = &net;
    port.direction = direction;
    if (source.resolved != nullptr) port.source_net = &source;
    return Record(port);
  }
};

inline std::string PortRecord(Direction direction,
                              const std::vector<PortDriver>& drivers) {
  PortNetVcd port;
  for (const PortDriver& driver : drivers) port.Drive(port.net, driver);
  return port.RecordOfNet(direction);
}
