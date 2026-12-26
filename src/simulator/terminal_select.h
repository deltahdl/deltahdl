#pragma once

#include <algorithm>
#include <cstdint>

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

inline PackedLevel TerminalElementsOf(const Variable& var) {
  return {.range = var.DeclaredRange(),
          .elem_width = std::max(var.packed_elem_width, 1U)};
}

inline SelectedBits SelectedBitsOf(const TerminalSelect& select,
                                   const PackedLevel& elements) {
  const int64_t kLeft = elements.range.OffsetOf(select.left);
  const int64_t kRight = elements.range.OffsetOf(select.right);
  return {.whole = !select.present,
          .is_bit = select.is_bit,
          .low = std::min(kLeft, kRight) * elements.elem_width,
          .high = (std::max(kLeft, kRight) + 1) * elements.elem_width - 1};
}

}  // namespace delta
