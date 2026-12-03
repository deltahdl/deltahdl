#pragma once

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_specify.h"
#include "simulator/specify_path_delay.h"

namespace delta {

class SimContext;
class Scheduler;

struct TerminalSelect {
  bool present = false;
  int64_t left = 0;
  int64_t right = 0;
  bool operator==(const TerminalSelect&) const = default;
};

struct DelayedSignalTarget {
  std::string name;
  bool indexed = false;
  int64_t index = 0;
};

struct TimingCheckEntry {
  TimingCheckKind kind = TimingCheckKind::kSetup;
  std::string ref_signal;
  SpecifyEdge ref_edge = SpecifyEdge::kNone;
  std::string data_signal;
  SpecifyEdge data_edge = SpecifyEdge::kNone;
  TerminalSelect ref_select;
  TerminalSelect data_select;
  DelayedSignalTarget delayed_ref;
  DelayedSignalTarget delayed_data;
  const TimingCheckDecl* decl = nullptr;

  std::vector<std::pair<char, char>> ref_edge_descriptors;
  std::vector<std::pair<char, char>> data_edge_descriptors;

  std::string inst_prefix;

  std::vector<const Expr*> source_limits;
  uint64_t limit = 0;
  uint64_t limit2 = 0;

  bool negative_timing_check_enabled = false;
  int64_t signed_limit = 0;
  int64_t signed_limit2 = 0;

  uint64_t threshold = 0;

  bool event_based_flag = false;
  bool remain_active_flag = false;

  int64_t start_edge_offset = 0;
  int64_t end_edge_offset = 0;
  int64_t delayed_signal_shift = 0;
  std::string notifier;

  std::string condition;

  SourceLoc loc;

  const Expr* ref_condition_expr = nullptr;
  const Expr* data_condition_expr = nullptr;
  const Expr* timestamp_condition_expr = nullptr;
  const Expr* timecheck_condition_expr = nullptr;
};

Logic4Word ToggleNotifierOnViolation(Logic4Word current);

enum class TimingCheckConditionKind : uint8_t {
  kPlain,
  kNegate,
  kEq,
  kCaseEq,
  kNeq,
  kCaseNeq,
};

bool IsDeterministicTimingCheckCondition(TimingCheckConditionKind kind);

bool TimingCheckConditionEnables(TimingCheckConditionKind kind,
                                 Logic4Word conditioning_lsb,
                                 uint8_t scalar_constant_bit);

struct TimingCheckConditionClass {
  TimingCheckConditionKind kind = TimingCheckConditionKind::kPlain;
  uint8_t scalar_constant_bit = 0;
};

TimingCheckConditionClass ClassifyTimingCheckCondition(const Expr* condition);

const Expr* TimingCheckConditioningSignal(const Expr* condition);

bool TimingCheckUsesDelayedSignals(TimingCheckKind kind);

bool EvaluatedOnDelayedSignals(const TimingCheckEntry& check);

struct AdjustedNegativeTimingLimit {
  uint64_t limit;
  bool warn;
};

AdjustedNegativeTimingLimit AdjustNegativeTimingCheckLimit(
    int64_t adjusted_limit);

int64_t FirstLimitDelayShift(const TimingCheckEntry& check);

AdjustedNegativeTimingLimit ShiftTimingCheckLimit(uint64_t limit,
                                                  int64_t shift);

bool ZeroSmallestNegativeTimingLimit(std::vector<int64_t>& limits);

bool NegativeTimingCheckOptionActive(bool negative_timing_check_option_enabled,
                                     bool all_timing_checks_disabled);

struct TimingCheckInvocationOptions {
  bool negative_timing_checks = false;
  bool all_timing_checks_off = false;
};

bool NegativeTimingCheckValuesAccepted(
    bool negative_value_present, const TimingCheckInvocationOptions& options);

TimingCheckEntry BuildTimingCheckUnderOptions(
    const TimingCheckDecl& decl, SimContext& ctx, Arena& arena,
    const TimingCheckInvocationOptions& options);

}  // namespace delta
