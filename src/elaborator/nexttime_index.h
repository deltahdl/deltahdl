#pragma once

namespace delta {

struct NexttimeIndex {
  bool is_constant = false;
  bool is_integer = false;
  long long value = 0;
};

bool IsNexttimeIndexWellFormed(const NexttimeIndex& index);

}  // namespace delta
