#pragma once

#include <cstdint>
#include <cstdlib>

enum class ModelGateType : uint8_t {
  kAnd,
  kNand,
  kOr,
  kNor,
  kXor,
  kXnor,
  kBuf,
  kNot,
  kBufif0,
  kBufif1,
  kNotif0,
  kNotif1,
  kNmos,
  kPmos,
  kRnmos,
  kRpmos,
  kTran,
  kRtran,
  kTranif0,
  kTranif1,
  kRtranif0,
  kRtranif1,
  kCmos,
  kRcmos,
  kPullup,
  kPulldown,
};

struct GateDeclInfo {
  bool has_strength = false;
  bool has_name = false;
  bool has_range = false;
  uint32_t terminal_count = 0;
};

inline bool ValidateGateDecl(const GateDeclInfo& info);

inline bool CanHaveStrengthSpec(ModelGateType type);

inline uint32_t ComputeArraySize(int32_t lhi, int32_t rhi);

inline bool ValidateGateDecl(const GateDeclInfo& info) {
  return !info.has_range || info.has_name;
}

inline bool CanHaveStrengthSpec(ModelGateType type) {
  switch (type) {
    case ModelGateType::kAnd:
    case ModelGateType::kNand:
    case ModelGateType::kOr:
    case ModelGateType::kNor:
    case ModelGateType::kXor:
    case ModelGateType::kXnor:
    case ModelGateType::kBuf:
    case ModelGateType::kNot:
    case ModelGateType::kBufif0:
    case ModelGateType::kBufif1:
    case ModelGateType::kNotif0:
    case ModelGateType::kNotif1:
    case ModelGateType::kPullup:
    case ModelGateType::kPulldown:
      return true;
    case ModelGateType::kNmos:
    case ModelGateType::kPmos:
    case ModelGateType::kRnmos:
    case ModelGateType::kRpmos:
    case ModelGateType::kTran:
    case ModelGateType::kRtran:
    case ModelGateType::kTranif0:
    case ModelGateType::kTranif1:
    case ModelGateType::kRtranif0:
    case ModelGateType::kRtranif1:
    case ModelGateType::kCmos:
    case ModelGateType::kRcmos:
      return false;
  }
  return false;
}

inline uint32_t ComputeArraySize(int32_t lhi, int32_t rhi) {
  return static_cast<uint32_t>(std::abs(lhi - rhi)) + 1;
}
