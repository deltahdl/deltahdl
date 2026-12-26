#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

#include "common/types.h"
#include "simulator/module_path_delay.h"

namespace delta {

class Arena;

class ModulePathLanes {
 public:
  ModulePathLanes(const ModulePathDrive& drive, const Logic4Vec& held,
                  const std::optional<ModulePathBits>& bits);

  uint32_t ValueWidth() const { return lanes_.front().value_width; }

  void Follow(const ModulePathDrive& drive, const ModulePathTarget& target);

  bool Settled() const;

  uint64_t NextTicks() const;

  bool Release(uint64_t now);

  Logic4Vec Place(const Logic4Vec& value, Arena& arena) const;

 private:
  struct Value {
    Logic4Vec whole;
    Logic4Word bit;
    PathLevel level = PathLevel::kZero;

    bool SameAs(const Value& other) const;
  };

  struct Edge {
    uint64_t ticks = 0;
    Value value;
    uint64_t leaves_at = 0;
    std::optional<uint64_t> decided_at;
  };

  struct Lane {
    std::optional<int64_t> output_bit;
    uint32_t value_bit = 0;
    uint32_t value_width = 0;
    Value held;
    std::vector<Edge> pending;

    const Value& Last() const;
    Value Read(const Logic4Vec& value) const;
    bool DecidedAt(uint64_t now) const;
  };

  struct Step;

  static void Schedule(Lane& lane, const Value& to, const Step& step);

  static bool PlaceBeside(Lane& lane, const Edge& trailing,
                          const ModulePathDelay& delay, const Step& step);

  static void LeadWithX(Lane& lane, uint64_t ticks, Arena& arena);

  std::vector<Lane> lanes_;
};

}  // namespace delta
