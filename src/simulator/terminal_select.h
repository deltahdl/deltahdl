#pragma once

#include <algorithm>
#include <cstdint>

#include "common/packed_range.h"
#include "simulator/variable.h"

namespace delta {

struct TerminalSelect {
  bool present = false;
  bool is_bit = false;
  int64_t left = 0;
  int64_t right = 0;
  bool operator==(const TerminalSelect&) const = default;
};

struct SelectedBits {
  bool whole = true;
  bool is_bit = false;
  int64_t low = 0;
  int64_t high = 0;

  bool Holds(int64_t bit) const { return whole || (bit >= low && bit <= high); }

  int64_t LowBit() const { return whole ? 0 : low; }
};

inline SelectedBits SelectedBitsOf(const TerminalSelect& select,
                                   const PackedRange& declared) {
  const int64_t kLeft = declared.OffsetOf(select.left);
  const int64_t kRight = declared.OffsetOf(select.right);
  return SelectedBits{!select.present, select.is_bit, std::min(kLeft, kRight),
                      std::max(kLeft, kRight)};
}

inline SelectedBits SelectedBitsOf(const TerminalSelect& select,
                                   const PackedLevel& elements) {
  SelectedBits bits = SelectedBitsOf(select, elements.range);
  bits.low *= elements.elem_width;
  bits.high = (bits.high + 1) * elements.elem_width - 1;
  return bits;
}

}  // namespace delta
