#ifndef DELTA_SIMULATOR_SVA_ENGINE_QUEUES_H_
#define DELTA_SIMULATOR_SVA_ENGINE_QUEUES_H_

#include <cstdint>
#include <string_view>

#include "common/types.h"

namespace delta {

Region ConcurrentAssertActionRegion();

enum class AssertControlType : uint8_t {
  kLock = 1,
  kUnlock = 2,
  kOn = 3,
  kOff = 4,
  kKill = 5,
  kPassOn = 6,
  kPassOff = 7,
  kFailOn = 8,
  kFailOff = 9,
  kNonvacuousOn = 10,
  kVacuousOff = 11,
};

inline constexpr uint32_t kAssertionTypeDefault = 255;

inline constexpr uint32_t kDirectiveTypeDefault = 7;

enum class AssertionTypeBit : std::uint8_t {
  kConcurrent = 1,
  kSimpleImmediate = 2,
  kObservedDeferredImmediate = 4,
  kFinalDeferredImmediate = 8,
  kExpect = 16,
  kUnique = 32,
  kUnique0 = 64,
  kPriority = 128,
};

enum class DirectiveTypeBit : std::uint8_t {
  kAssert = 1,
  kCover = 2,
  kAssume = 4,
};

struct AssertControlInvocation {
  uint32_t control_type = 0;
  uint32_t assertion_type = 0;
  uint32_t directive_type = 0;
};

bool EquivalentAssertControlForTask(std::string_view task_name,
                                    AssertControlInvocation& out);

}  // namespace delta

#endif
