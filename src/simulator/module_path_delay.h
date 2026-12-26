#pragma once

#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "simulator/exec_task.h"
#include "simulator/terminal_select.h"
#include "simulator/variable.h"

namespace delta {

class Arena;
class SimContext;
class SpecifyManager;
struct ArrayInfo;
struct PathDelay;

enum class PathLevel : uint8_t {
  kZero = 0,
  kOne = 1,
  kX = 2,
  kZ = 3,
};

PathLevel PathLevelOf(const Logic4Vec& v);

uint8_t PathTransitionSlot(PathLevel from, PathLevel to);

uint8_t ModulePathTransitionSlot(const Logic4Vec& from, const Logic4Vec& to);

bool IsModulePathOutput(const SpecifyManager& mgr, std::string_view output);

struct ModulePathBits {
  uint32_t value_low = 0;
  int64_t output_low = 0;
  int64_t output_high = 0;
};

struct ModulePathMove {
  uint64_t at = 0;
  uint64_t before = 0;
};

struct ModulePathTarget {
  Logic4Vec value;
  uint64_t distributed_ticks = 0;
};

struct ModulePathDrive {
  SimContext& ctx;
  Arena& arena;
  const SpecifyManager& mgr;
  std::string_view output;
  const std::vector<std::string_view>& sources;
  bool at_port;
  std::optional<ModulePathBits> bits;
  std::vector<ModulePathMove>& moves;
  std::function<ModulePathTarget()> evaluate;
  const std::function<void(const Logic4Vec&)>& commit;
};

struct ModulePathDelay {
  uint64_t ticks = 0;
  uint64_t reject_limit = 0;
  uint64_t error_limit = 0;
  uint64_t source_ticks = 0;
};

PackedLevel ModulePathArrayElements(const ArrayInfo& info);

class ModulePathChoice {
 public:
  explicit ModulePathChoice(const ModulePathDrive& drive);

  ModulePathDelay DelayOf(std::optional<int64_t> output_bit, uint8_t slot,
                          uint64_t moved_before) const;

 private:
  struct Path {
    const PathDelay* delay = nullptr;
    const Variable* source = nullptr;
    SelectedBits from;
    SelectedBits to;
    bool active = false;

    uint64_t SourceTicks(std::optional<int64_t> output_bit) const;
  };

  std::vector<Path> paths_;
};

void WatchModulePathSources(const SpecifyManager& mgr, SimContext& ctx);

std::vector<std::string> ModulePathSourcesOf(const SpecifyManager& mgr,
                                             std::string_view output);

ExecTask RunModulePathTransition(const ModulePathDrive& drive,
                                 const Logic4Vec& held,
                                 ModulePathTarget target);

}  // namespace delta
