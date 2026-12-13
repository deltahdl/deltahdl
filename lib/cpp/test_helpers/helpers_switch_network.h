#pragma once

#include <cstdint>

#include "common/types.h"
#include "simulator/variable.h"

using namespace delta;

static constexpr uint8_t kValX = 2;
static constexpr uint8_t kValZ = 3;

inline uint8_t ValOf(const Variable& v) {
  uint8_t a = v.value.words[0].aval & 1U;
  uint8_t b = v.value.words[0].bval & 1U;
  if (b == 0) return a;
  return a ? kValX : kValZ;
}
