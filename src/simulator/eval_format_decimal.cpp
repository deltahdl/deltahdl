#include <algorithm>
#include <cmath>
#include <cstdint>
#include <string>
#include <vector>

#include "common/types.h"
#include "simulator/eval_format_internal.h"

namespace delta {

namespace {

std::vector<uint32_t> MagnitudeLimbs(const Logic4Vec& val, bool negative) {
  std::vector<uint32_t> limbs;
  const uint32_t kLimbs = (val.width + 31) / 32;
  limbs.reserve(kLimbs);
  uint64_t carry = 1;
  for (uint32_t i = 0; i < kLimbs; ++i) {
    const Logic4Word kWord = val.words[i / 2];
    const auto kValue =
        static_cast<uint32_t>((kWord.aval & ~kWord.bval) >> ((i % 2) * 32));
    const uint32_t kValid = std::min(val.width - i * 32, 32U);
    const uint32_t kMask = ~uint32_t{0} >> (32 - kValid);
    if (!negative) {
      limbs.push_back(kValue & kMask);
      continue;
    }
    const uint64_t kSum = static_cast<uint64_t>(~kValue & kMask) + carry;
    limbs.push_back(static_cast<uint32_t>(kSum) & kMask);
    carry = kSum >> 32U;
  }
  return limbs;
}

constexpr uint32_t kChunkBase = 1000000000u;
constexpr uint32_t kChunkDigits = 9;

uint32_t DivideLimbsByChunkBase(std::vector<uint32_t>& limbs) {
  uint64_t rem = 0;
  for (auto it = limbs.rbegin(); it != limbs.rend(); ++it) {
    uint64_t cur = (rem << 32U) | *it;
    *it = static_cast<uint32_t>(cur / kChunkBase);
    rem = cur % kChunkBase;
  }
  return static_cast<uint32_t>(rem);
}

bool LimbsAreZero(const std::vector<uint32_t>& limbs) {
  for (uint32_t limb : limbs) {
    if (limb != 0) return false;
  }
  return true;
}

}  // namespace

std::string FormatDecimalDigits(const Logic4Vec& val) {
  const uint32_t kTop = val.width - 1;
  const Logic4Word kTopWord = val.words[kTop / 64];
  const bool kNegative =
      val.is_signed &&
      (((kTopWord.aval & ~kTopWord.bval) >> (kTop % 64)) & 1U) != 0;
  std::vector<uint32_t> limbs = MagnitudeLimbs(val, kNegative);
  std::string digits;
  while (!LimbsAreZero(limbs)) {
    uint32_t chunk = DivideLimbsByChunkBase(limbs);
    std::string part = std::to_string(chunk);
    if (!LimbsAreZero(limbs)) {
      part.insert(0, kChunkDigits - part.size(), '0');
    }
    digits.insert(0, part);
  }
  if (digits.empty()) digits = "0";
  return kNegative ? "-" + digits : digits;
}

uint32_t AutoDecimalFieldWidth(const Logic4Vec& val) {
  uint32_t bits = val.width;
  if (bits == 0) bits = 1;
  uint32_t mag_bits = val.is_signed ? bits - 1 : bits;
  uint32_t digits = 1;
  if (mag_bits >= 64) {
    digits = static_cast<uint32_t>(std::floor(mag_bits * std::log10(2.0))) + 1;
  } else if (mag_bits > 0) {
    uint64_t max_mag =
        val.is_signed ? uint64_t{1} << mag_bits : (uint64_t{1} << mag_bits) - 1;
    while (max_mag >= 10) {
      max_mag /= 10;
      ++digits;
    }
  }
  return digits + (val.is_signed ? 1u : 0u);
}

}  // namespace delta
