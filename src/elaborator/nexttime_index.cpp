#include "elaborator/nexttime_index.h"

namespace delta {

bool IsNexttimeIndexWellFormed(const NexttimeIndex& index) {
  if (!index.is_constant) return false;
  if (!index.is_integer) return false;
  return index.value >= 0;
}

}  // namespace delta
