#pragma once

#include <cstdint>

#include "common/types.h"

using namespace delta;

struct NetDeclInfo {
  NetType type = NetType::kWire;
  bool has_charge_strength = false;
  bool is_vectored = false;
  bool is_scalared = false;
  bool is_interconnect = false;
  uint32_t packed_dim_count = 0;
  uint32_t delay_count = 0;
  bool has_data_type = false;
  bool has_drive_strength = false;
  bool has_assignment = false;
};

inline bool ValidateNetDecl(const NetDeclInfo& info);

static inline bool ValidateInterconnectDecl(const NetDeclInfo& info) {
  if (info.has_data_type) return false;
  if (info.has_drive_strength) return false;
  if (info.has_charge_strength) return false;
  if (info.has_assignment) return false;
  return info.delay_count <= 1;
}

inline bool ValidateNetDecl(const NetDeclInfo& info) {
  if (info.has_charge_strength && info.type != NetType::kTrireg &&
      !info.is_interconnect)
    return false;
  if ((info.is_vectored || info.is_scalared) && info.packed_dim_count == 0)
    return false;
  if (info.is_interconnect) return ValidateInterconnectDecl(info);
  return true;
}
