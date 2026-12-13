#include <cstdint>
#include <string_view>

#include "common/types.h"
#include "simulator/sva_engine_queues.h"

namespace delta {

Region ConcurrentAssertActionRegion() { return Region::kReactive; }

bool EquivalentAssertControlForTask(std::string_view task_name,
                                    AssertControlInvocation& out) {
  constexpr uint32_t kStatusAssertionType = 15;
  constexpr uint32_t kActionAssertionType = 31;
  constexpr uint32_t kDirective = 7;
  auto set = [&](uint32_t control_type, uint32_t assertion_type) {
    out.control_type = control_type;
    out.assertion_type = assertion_type;
    out.directive_type = kDirective;
    return true;
  };
  if (task_name == "$asserton") {
    return set(static_cast<uint32_t>(AssertControlType::kOn),
               kStatusAssertionType);
  }
  if (task_name == "$assertoff") {
    return set(static_cast<uint32_t>(AssertControlType::kOff),
               kStatusAssertionType);
  }
  if (task_name == "$assertkill") {
    return set(static_cast<uint32_t>(AssertControlType::kKill),
               kStatusAssertionType);
  }
  if (task_name == "$assertpasson") {
    return set(static_cast<uint32_t>(AssertControlType::kPassOn),
               kActionAssertionType);
  }
  if (task_name == "$assertpassoff") {
    return set(static_cast<uint32_t>(AssertControlType::kPassOff),
               kActionAssertionType);
  }
  if (task_name == "$assertfailon") {
    return set(static_cast<uint32_t>(AssertControlType::kFailOn),
               kActionAssertionType);
  }
  if (task_name == "$assertfailoff") {
    return set(static_cast<uint32_t>(AssertControlType::kFailOff),
               kActionAssertionType);
  }
  if (task_name == "$assertnonvacuouson") {
    return set(static_cast<uint32_t>(AssertControlType::kNonvacuousOn),
               kActionAssertionType);
  }
  if (task_name == "$assertvacuousoff") {
    return set(static_cast<uint32_t>(AssertControlType::kVacuousOff),
               kActionAssertionType);
  }
  return false;
}

}  // namespace delta
