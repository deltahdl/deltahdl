#include "simulator/vpi_value_strength.h"

#include <cstdint>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/net.h"
#include "simulator/variable.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {

namespace {

struct NetBits {
  Net* net = nullptr;
  uint32_t lo = 0;
};

NetBits StrengthBitsOf(const VpiObject& obj, uint32_t offset) {
  const VpiObject* at = &obj;
  while (at->net == nullptr && at->member_of != nullptr) {
    offset += at->member_offset;
    at = at->member_of;
  }
  if (at->net != nullptr && at->net->is_user_nettype) return {};
  return {at->net, offset};
}

PLI_INT32 StrengthCode(Strength level) {
  return static_cast<PLI_INT32>(1U << static_cast<unsigned>(level));
}

}  // namespace

void VpiReportNetStrengths(const VpiObject& obj, uint32_t offset,
                           uint32_t width, s_vpi_value& value) {
  if (value.format != vpiStrengthVal) return;
  const NetBits kBits = StrengthBitsOf(obj, offset);
  if (kBits.net == nullptr) return;
  for (uint32_t i = 0; i < width; ++i) {
    const NetStrength kHeld = kBits.net->BitStrength(kBits.lo + i);
    value.value.strength[i].s0 = StrengthCode(kHeld.s0_hi);
    value.value.strength[i].s1 = StrengthCode(kHeld.s1_hi);
  }
}

void VpiOverrideNetStrengths(const VpiObject& obj, uint32_t offset,
                             uint32_t width) {
  const NetBits kBits = StrengthBitsOf(obj, offset);
  if (kBits.net == nullptr) return;
  Arena scratch;
  kBits.net->OverrideStrength(
      kBits.lo, ExtractBitField(scratch, obj.var->value, offset, width));
}

}  // namespace delta
