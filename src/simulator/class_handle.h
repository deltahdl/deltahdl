#pragma once

#include <cstdint>

namespace delta {

inline constexpr uint64_t kNullClassHandle = 0;
inline constexpr uint32_t kClassHandleMarkAt = 48;
inline constexpr uint64_t kClassHandleMark = uint64_t{0x5AC3}
                                             << kClassHandleMarkAt;

constexpr uint64_t IdOfClassHandle(uint64_t handle) {
  return handle == kNullClassHandle ? 0 : handle ^ kClassHandleMark;
}

}  // namespace delta
