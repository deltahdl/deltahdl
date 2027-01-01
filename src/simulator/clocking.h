#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"

namespace delta {

class Arena;
class Scheduler;
class SimContext;
struct Event;
struct Process;
struct Variable;

Region SynchronousDriveRegion();

SimTime SynchronousDriveEffectiveTime(SimTime now, bool event_now,
                                      SimTime next_event_time, SimTime skew);

struct ClockvarDrive {
  std::string_view block_name;
  std::string_view signal_name;
  Logic4Snapshot value;
  uint32_t cycles = 0;
  const Expr* target = nullptr;
};

enum class ClockingDir : uint8_t {
  kInput,
  kOutput,
  kInout,
};

struct ClockingSignal {
  std::string_view signal_name;
  const Expr* target_expr = nullptr;
  Variable* variable = nullptr;
  ClockingDir direction = ClockingDir::kInput;
  SimTime skew{0};
  bool is_explicit_zero_skew = false;
  bool is_one_step_skew = false;
  Edge sample_edge = Edge::kNone;
  Edge drive_edge = Edge::kNone;
};

const struct ClockingBlock* ResolveClockingBlockOf(const Expr* block_expr,
                                                   SimContext& ctx);

bool TryClockvarMemberAccess(std::string_view base_name,
                             std::string_view field_name, SimContext& ctx,
                             Arena& arena, Logic4Vec& out);
bool TryCheckerFormalClockvar(const Variable* formal, SimContext& ctx,
                              Arena& arena, Logic4Vec& out);
bool TryClockvarPathRead(const Expr* expr, SimContext& ctx, Arena& arena,
                         Logic4Vec& out);

std::string ClockingSignalName(std::string_view inst_prefix,
                               std::string_view signal_name);

struct ClockingBlock {
  std::string_view name;
  std::string_view inst_prefix;
  std::string_view clock_signal;
  Edge clock_edge = Edge::kPosedge;
  const Expr* clock_iff = nullptr;
  SimTime default_input_skew{0};
  SimTime default_output_skew{0};
  std::vector<ClockingSignal> signals;
  bool is_global = false;
  std::shared_ptr<Process> scope;
};

class ClockingManager {
 public:
  void Register(ClockingBlock block);
  void AddBlockAlias(std::string_view alias, std::string_view target) {
    block_aliases_[std::string(alias)] = std::string(target);
  }
  void Attach(SimContext& ctx, Scheduler& sched);
  const ClockingBlock* Find(std::string_view name) const;
  const ClockingBlock* FindInScope(std::string_view name,
                                   const SimContext& ctx) const;
  SimTime GetOutputSkew(std::string_view block_name,
                        std::string_view signal_name) const;
  void ScheduleOutputDrive(const ClockvarDrive& drive, SimContext& ctx,
                           Scheduler& sched);
  void ScheduleCycleDelayedDrive(const ClockvarDrive& drive, SimContext& ctx,
                                 Scheduler& sched);
  static std::string SampleVariableName(std::string_view block_name,
                                        std::string_view signal_name) {
    return "$clockvar." + std::string(block_name) + "." +
           std::string(signal_name);
  }
  void SampleInputValue(std::string_view block_name,
                        std::string_view signal_name, Logic4Snapshot value,
                        Arena& arena);
  bool AwaitsItsFirstSample(const Variable* held) const {
    return unsampled_.contains(held);
  }

  const Logic4Snapshot* GetSampledVec(std::string_view block_name,
                                      std::string_view signal_name) const;
  const ClockingSignal* FindBlockSignal(const ClockingBlock& block,
                                        std::string_view signal_name) const {
    return FindSignal(block, signal_name);
  }

  void SetDefaultClocking(std::string_view name) { default_clocking_ = name; }
  void SetScopeDefaultClocking(std::string_view inst_prefix,
                               std::string_view name) {
    scope_default_clocking_[std::string(inst_prefix)] = name;
  }
  std::string_view DefaultClockingFor(const SimContext& ctx) const;

  void SetGlobalClocking(std::string_view name) { global_clocking_ = name; }

  void SetBlockEventVar(std::string_view block_name, Variable* var);
  bool IsBlockEventVar(const Variable* var) const;

  using EdgeCallback = std::function<bool()>;
  void RegisterEdgeWait(std::string_view block_name, EdgeCallback wait);

  void NotifyBlockEvent(std::string_view block_name);
  void InvokeEdgeCallbacks(std::string_view block_name);

  void MarkBlockEventTime(std::string_view block_name, SimTime t);

  bool DidBlockEventOccurAt(std::string_view block_name, SimTime t) const;

  bool ZeroCycleDelayProceeds(std::string_view block_name, SimTime now) const;

  Variable* ClockvarVariable(const ClockingBlock& block,
                             std::string_view signal_name,
                             SimContext& ctx) const;

  void RecordStepValues(SimContext& ctx);
  const Logic4Snapshot* PrevStepValue(std::string_view block_name,
                                      std::string_view signal_name) const;
  const Logic4Snapshot* ValueAtTime(std::string_view block_name,
                                    std::string_view signal_name,
                                    SimTime t) const;
  void RecordEdgeSample(std::string_view block_name,
                        std::string_view signal_name, Logic4Snapshot value);
  const Logic4Snapshot* EdgeSample(std::string_view block_name,
                                   std::string_view signal_name) const;
  void BindCheckerFormal(const Variable* formal, std::string block_name,
                         std::string field);
  const std::pair<std::string, std::string>* CheckerFormal(
      const Variable* formal) const;

 private:
  using SampleKey = std::pair<std::string, std::string>;
  struct PairHash {
    size_t operator()(const SampleKey& p) const {
      auto h1 = std::hash<std::string>{}(p.first);
      auto h2 = std::hash<std::string>{}(p.second);
      return h1 ^ (h2 << 1U);
    }
  };

  void CreateSampleVariables(SimContext& ctx);
  struct DriveEdge {
    Variable* clock = nullptr;
    Edge edge = Edge::kNone;
    SimTime drive_time{0};
  };
  static void ScheduleDriveEvent(const DriveEdge& when, Event* ev,
                                 Scheduler& sched);
  static void RecordHistory(
      std::vector<std::pair<SimTime, Logic4Snapshot>>& history, SimTime now,
      Logic4Snapshot value, SimTime reach);
  const ClockingSignal* FindSignal(const ClockingBlock& block,
                                   std::string_view signal_name) const;

  std::vector<ClockingBlock> blocks_;
  std::unordered_map<std::string_view, size_t> name_index_;
  std::unordered_map<std::string, std::string> block_aliases_;
  std::unordered_map<SampleKey, Logic4Snapshot, PairHash> sampled_values_;
  std::string_view default_clocking_;
  std::unordered_map<std::string, std::string_view> scope_default_clocking_;
  std::string_view global_clocking_;
  std::unordered_map<std::string_view, Variable*> block_event_vars_;
  std::unordered_map<std::string, std::vector<EdgeCallback>> edge_callbacks_;
  std::unordered_map<std::string, SimTime> last_event_time_;
  std::unordered_map<SampleKey, Logic4Snapshot, PairHash> prev_step_values_;
  std::unordered_map<SampleKey, std::vector<std::pair<SimTime, Logic4Snapshot>>,
                     PairHash>
      step_history_;
  SimTime history_reach_{0};
  std::unordered_map<SampleKey, Logic4Snapshot, PairHash> edge_samples_;
  std::unordered_map<SampleKey, Variable*, PairHash> sample_vars_;
  std::unordered_set<const Variable*> unsampled_;
  std::unordered_map<const Variable*, SampleKey> checker_formals_;
};

}  // namespace delta
