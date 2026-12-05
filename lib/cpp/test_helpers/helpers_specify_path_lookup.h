#pragma once

#include <cstdint>
#include <string_view>

#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"

using namespace delta;

inline const PathDelay* PathDelayBetween(const SpecifyManager& mgr,
                                         std::string_view src,
                                         std::string_view dst) {
  for (const auto& pd : mgr.GetPathDelays()) {
    if (pd.src_port == src && pd.dst_port == dst) return &pd;
  }
  return nullptr;
}

inline uint64_t RiseDelayBetween(const SpecifyManager& mgr,
                                 std::string_view src, std::string_view dst) {
  const PathDelay* pd = PathDelayBetween(mgr, src, dst);
  return pd != nullptr ? pd->delays[0] : 0;
}
