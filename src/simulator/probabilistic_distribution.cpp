#include "simulator/probabilistic_distribution.h"

#include <cstdint>

namespace delta {

int32_t RtlDistRandom(int32_t* seed) {
  return RtlDistUniform(seed, INT32_MIN, INT32_MAX);
}

}  // namespace delta
