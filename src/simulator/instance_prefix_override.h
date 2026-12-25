#pragma once

#include <string>
#include <string_view>
#include <utility>

namespace delta {

struct Process;

struct InstancePrefixOverrideState {
  bool active = false;
  std::string prefix;
  const Process* holder = nullptr;

  bool HeldBy(const Process* running) const {
    return active && holder == running;
  }
};

struct InstancePrefixOverrideSlot {
  InstancePrefixOverrideState& state;
  const Process* running;
};

class InstancePrefixOverride {
 public:
  InstancePrefixOverride(const InstancePrefixOverrideSlot& slot,
                         std::string_view prefix)
      : state_(slot.state), saved_(slot.state) {
    state_ = {
        .active = true, .prefix = std::string(prefix), .holder = slot.running};
  }

  ~InstancePrefixOverride() { state_ = std::move(saved_); }

  InstancePrefixOverride(const InstancePrefixOverride&) = delete;
  InstancePrefixOverride& operator=(const InstancePrefixOverride&) = delete;

 private:
  InstancePrefixOverrideState& state_;
  InstancePrefixOverrideState saved_;
};

}  // namespace delta
