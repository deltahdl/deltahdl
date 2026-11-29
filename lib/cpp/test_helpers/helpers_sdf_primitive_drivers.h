#pragma once

#include <string>
#include <string_view>

#include "fixture_sdf_design.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"

using namespace delta;

inline SpecifyManager* ManagerOfRun(SdfDesign& design, const std::string& src) {
  if (!design.Lower(src)) return nullptr;
  SpecifyManager* installed = design.f.ctx.GetSpecifyManager();
  if (installed == nullptr) return nullptr;
  design.f.scheduler.Run();
  return installed;
}

inline const PrimitiveDriver* DriverFound(const SpecifyManager& mgr,
                                          std::string_view prefix,
                                          std::string_view port) {
  for (const auto& driver : mgr.GetPrimitiveDrivers()) {
    if (driver.inst_prefix == prefix && driver.output_port == port) {
      return &driver;
    }
  }
  return nullptr;
}

inline constexpr int kRiseSlot = 0;
