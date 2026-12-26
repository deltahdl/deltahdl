#ifndef DELTA_SIMULATOR_SVA_ENGINE_SAMPLING_H_
#define DELTA_SIMULATOR_SVA_ENGINE_SAMPLING_H_

#include <cstddef>
#include <cstdint>
#include <functional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/types.h"

namespace delta {

class Arena;
struct Expr;
struct InstanceBindings;
struct QueueObject;
struct Variable;

enum class SampleMode : uint8_t {
  kPreponed = 0,
  kDefault = 2,
};

struct SampledValue {
  uint64_t value = 0;
  SampleMode mode = SampleMode::kPreponed;
};

SampledValue SampleStaticVariable(uint64_t preponed_value, SimTime t,
                                  uint64_t type_default);

struct SampleSite {
  const Expr* site = nullptr;
  uint64_t variant = 0;
  uint64_t now = 0;
};

class AssertionSampleStore {
 public:
  void Register(const Variable* var, Arena& arena);

  void ExcludeFromSampling(const Variable* var) { excluded_.insert(var); }

  void RegisterQueue(const QueueObject* queue, Arena& arena);

  void Refill(Arena& arena);

  const std::vector<Logic4Vec>* ReadQueueWithinProperty(
      const QueueObject* queue, SimTime t) const;

  const Logic4Vec* Read(const Variable* var, SimTime t) const;

  const Logic4Vec* ReadWithinProperty(const Variable* var, SimTime t) const {
    if (!evaluating_property_ && !procedure_reads_sampled_) return nullptr;
    if (!reading_defaults_) return Read(var, t);
    auto it = entries_.find(var);
    return it == entries_.end() ? nullptr : &it->second.default_value;
  }

  void SetEvaluatingProperty(bool on) { evaluating_property_ = on; }
  bool EvaluatingProperty() const { return evaluating_property_; }

  void SetProcedureReadsSampled(bool on) { procedure_reads_sampled_ = on; }

  void SetInstanceBindings(const InstanceBindings* bindings) {
    bindings_ = bindings;
  }
  const InstanceBindings* Bindings() const { return bindings_; }

  struct OperandRead {
    uint64_t started = 0;
    const Expr* expr = nullptr;
    bool held = false;
  };
  void SetOperandLog(std::vector<OperandRead>* log) { operand_log_ = log; }
  std::vector<OperandRead>* OperandLog() const { return operand_log_; }
  void NoteAttemptStepped(uint64_t started) {
    attempt_started_ = started;
    if (operand_log_ != nullptr)
      operand_log_->push_back({started, nullptr, false});
  }
  void NoteOperand(const Expr* expr, bool held) {
    (held ? last_held_ : last_refused_) = expr;
    if (operand_log_ != nullptr) {
      operand_log_->push_back({attempt_started_, expr, held});
    }
  }
  void ForgetOperands() {
    last_held_ = nullptr;
    last_refused_ = nullptr;
  }
  const Expr* DecidingOperand(bool matched) const {
    return matched || last_refused_ == nullptr ? last_held_ : last_refused_;
  }

  void SetClockTicks(uint32_t ticked) { clock_ticks_ = ticked; }
  uint32_t ClockTicks() const { return clock_ticks_; }

  struct Entry {
    Logic4Vec default_value;
    Logic4Vec preponed_value;
  };
  struct Snapshot {
    SimTime at;
    std::unordered_map<const Variable*, Entry> entries;
  };
  const Snapshot* TakeSnapshot(SimTime t, Arena& arena) const;
  void SetSnapshot(const Snapshot* snapshot) { snapshot_ = snapshot; }
  const Snapshot* InstalledSnapshot() const { return snapshot_; }
  SimTime StepTime(SimTime now) const {
    return snapshot_ != nullptr ? snapshot_->at : now;
  }

  void SetReadingDefaults(bool on) { reading_defaults_ = on; }

  const Logic4Vec* PastValue(const SampleSite& site, uint32_t ticks_back) const;

  void RecordTick(const SampleSite& site, const Logic4Vec& sampled,
                  uint32_t depth, Arena& arena);

  static Logic4Vec OwnedSample(const Logic4Vec& sampled, Arena& arena);

 private:
  struct QueueEntry {
    std::vector<Logic4Vec> default_elements;
    std::vector<Logic4Vec> preponed_elements;
  };

  struct SiteKey {
    const Expr* site;
    uint64_t variant;
    bool operator==(const SiteKey&) const = default;
  };
  struct SiteKeyHash {
    size_t operator()(const SiteKey& key) const {
      return std::hash<const Expr*>()(key.site) ^
             (std::hash<uint64_t>()(key.variant) << 1U);
    }
  };

  std::unordered_map<const Variable*, Entry> entries_;
  std::unordered_map<const QueueObject*, QueueEntry> queue_entries_;
  const InstanceBindings* bindings_ = nullptr;
  struct SiteHistory {
    std::vector<Logic4Vec> values;
    uint64_t recorded_at = UINT64_MAX;
  };
  std::unordered_map<SiteKey, SiteHistory, SiteKeyHash> tick_history_;
  std::unordered_set<const Variable*> excluded_;
  bool evaluating_property_ = false;
  bool procedure_reads_sampled_ = false;
  bool reading_defaults_ = false;
  uint32_t clock_ticks_ = ~0u;
  std::vector<OperandRead>* operand_log_ = nullptr;
  uint64_t attempt_started_ = 0;
  const Expr* last_held_ = nullptr;
  const Expr* last_refused_ = nullptr;
  const Snapshot* snapshot_ = nullptr;
};

}  // namespace delta

#endif
