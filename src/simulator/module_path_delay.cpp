#include "simulator/module_path_delay.h"

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/packed_range.h"
#include "common/types.h"
#include "parser/ast_specify.h"
#include "simulator/evaluation.h"
#include "simulator/instance_prefix_override.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"
#include "simulator/terminal_select.h"
#include "simulator/variable.h"

namespace delta {
namespace {

constexpr uint8_t kTransitionSlots[4][4] = {
    {0, 0, 6, 2},
    {1, 0, 8, 4},
    {9, 7, 0, 10},
    {5, 3, 11, 0},
};

bool IsHighZValue(const Logic4Vec& v) {
  if (v.nwords == 0) return false;
  for (uint32_t i = 0; i < v.nwords; ++i) {
    if (v.words[i].aval != 0) return false;
    if (v.words[i].bval == 0) return false;
  }
  return true;
}

bool PathEndsAt(const PathDelay& pd, std::string_view qualified) {
  if (qualified.size() != pd.inst_prefix.size() + pd.dst_port.size()) {
    return false;
  }
  return qualified.substr(0, pd.inst_prefix.size()) == pd.inst_prefix &&
         qualified.substr(pd.inst_prefix.size()) == pd.dst_port;
}

bool PathStartsAtOneOf(const PathDelay& pd,
                       const std::vector<std::string_view>& sources) {
  for (std::string_view src : sources) {
    if (pd.src_port == src) return true;
  }
  return false;
}

uint8_t BitLevel(const Logic4Word& word, unsigned bit) {
  if (((word.bval >> bit) & 1U) != 0U) return 2;
  return static_cast<uint8_t>((word.aval >> bit) & 1U);
}

uint8_t EdgeBetween(uint8_t from, uint8_t to) {
  if (from == to) return 0;
  if (from == 0 || to == 1) return Variable::kEdgeRise;
  return Variable::kEdgeFall;
}

uint8_t LsbEdge(const std::vector<Logic4Word>& seen, const Variable& var) {
  if (var.value.nwords == 0 || seen.empty()) return 0;
  return EdgeBetween(BitLevel(seen[0], 0), BitLevel(var.value.words[0], 0));
}

void RecordChangedBits(Variable& var, const std::vector<Logic4Word>& seen,
                       uint64_t now) {
  const size_t kWords = std::min<size_t>(var.value.nwords, seen.size());
  for (size_t i = 0; i < kWords; ++i) {
    uint64_t diff = (var.value.words[i].aval ^ seen[i].aval) |
                    (var.value.words[i].bval ^ seen[i].bval);
    while (diff != 0) {
      const auto kBit = static_cast<unsigned>(std::countr_zero(diff));
      const size_t kOffset = i * 64 + kBit;
      if (kOffset < var.bit_change_ticks.size()) {
        var.bit_change_ticks[kOffset] = now;
        var.bit_change_edges[kOffset] = EdgeBetween(
            BitLevel(seen[i], kBit), BitLevel(var.value.words[i], kBit));
      }
      diff &= diff - 1;
    }
  }
}

}  // namespace

PathLevel PathLevelOf(const Logic4Vec& v) {
  if (IsHighZValue(v)) return PathLevel::kZ;
  if (HasUnknownBits(v)) return PathLevel::kX;
  if (v.IsTruthy()) return PathLevel::kOne;
  return PathLevel::kZero;
}

uint8_t PathTransitionSlot(PathLevel from, PathLevel to) {
  return kTransitionSlots[static_cast<uint8_t>(from)][static_cast<uint8_t>(to)];
}

uint8_t ModulePathTransitionSlot(const Logic4Vec& from, const Logic4Vec& to) {
  return PathTransitionSlot(PathLevelOf(from), PathLevelOf(to));
}

std::vector<std::string> ModulePathSourcesOf(const SpecifyManager& mgr,
                                             std::string_view output) {
  std::vector<std::string> sources;
  for (const PathDelay& pd : mgr.GetPathDelays()) {
    if (!PathEndsAt(pd, output)) continue;
    std::string name = pd.inst_prefix + pd.src_port;
    if (std::find(sources.begin(), sources.end(), name) == sources.end()) {
      sources.push_back(std::move(name));
    }
  }
  return sources;
}

bool IsModulePathOutput(const SpecifyManager& mgr, std::string_view output) {
  for (const PathDelay& pd : mgr.GetPathDelays()) {
    if (PathEndsAt(pd, output)) return true;
  }
  return false;
}

uint64_t ModulePathChoice::Path::SourceTicks(
    std::optional<int64_t> output_bit) const {
  if (source == nullptr) return 0;
  SelectedBits bits = from;
  if (delay->joins_bit_to_bit && output_bit) {
    const int64_t kJoined = from.LowBit() + *output_bit - to.LowBit();
    bits = {.whole = false, .is_bit = true, .low = kJoined, .high = kJoined};
  }
  if (bits.whole) return source->last_change_ticks;
  const auto kWidth = static_cast<int64_t>(source->bit_change_ticks.size());
  uint64_t latest = 0;
  for (int64_t bit = std::max<int64_t>(bits.low, 0);
       bit < kWidth && bit <= bits.high; ++bit) {
    latest =
        std::max(latest, source->bit_change_ticks[static_cast<size_t>(bit)]);
  }
  return latest;
}

static PackedLevel ElementsOf(const Variable& var) {
  return {.range = var.DeclaredRange(),
          .elem_width = std::max(var.packed_elem_width, 1U)};
}

static uint8_t SourceEdge(const PathDelay& pd, const Variable& var) {
  if (!pd.src_range.present) return var.last_change_edge;
  const SelectedBits kBits = SelectedBitsOf(pd.src_range, ElementsOf(var));
  const auto kLsb = static_cast<size_t>(kBits.low);
  if (kLsb >= var.bit_change_edges.size()) return 0;
  return var.bit_change_edges[kLsb];
}

static bool ConditionalPathIsActive(const PathDelay& pd,
                                    const ModulePathDrive& drive) {
  if (pd.condition_expr == nullptr) return true;
  InstancePrefixOverride scope(drive.ctx.InstancePrefixOverride(),
                               pd.inst_prefix);
  Logic4Vec value = EvalExpr(pd.condition_expr, drive.ctx, drive.arena);
  if (value.nwords == 0) return false;
  return StateDependentPathConditionEnables(value.words[0]);
}

static bool CorrespondingConditionIsTrue(
    const std::vector<PathCandidate>& candidates,
    const PathDelay& ifnone_path) {
  for (const PathCandidate& candidate : candidates) {
    const PathDelay& pd = *candidate.path;
    if (pd.is_ifnone || pd.condition_expr == nullptr) continue;
    if (pd.src_port != ifnone_path.src_port) continue;
    if (candidate.condition_true) return true;
  }
  return false;
}

static void SettleIfnoneCandidates(std::vector<PathCandidate>& candidates) {
  for (PathCandidate& candidate : candidates) {
    if (!candidate.path->is_ifnone) continue;
    candidate.condition_true =
        !CorrespondingConditionIsTrue(candidates, *candidate.path);
  }
}

static bool EdgeSensitivePathIsActive(const PathDelay& pd,
                                      const Variable* source) {
  if (pd.edge == SpecifyEdge::kNone || source == nullptr) return true;
  const uint8_t kEdge = SourceEdge(pd, *source);
  if (pd.edge == SpecifyEdge::kPosedge) return kEdge == Variable::kEdgeRise;
  if (pd.edge == SpecifyEdge::kNegedge) return kEdge == Variable::kEdgeFall;
  return kEdge != 0;
}

PackedLevel ModulePathArrayElements(const ArrayInfo& info) {
  const int64_t kLow = info.lo;
  const int64_t kHigh = kLow + info.size - 1;
  return {.range = info.is_descending ? PackedRange{kHigh, kLow}
                                      : PackedRange{kLow, kHigh},
          .elem_width = info.elem_width};
}

static PackedLevel OutputElements(const ModulePathDrive& drive) {
  if (const ArrayInfo* info = drive.ctx.FindArrayInfo(drive.output))
    return ModulePathArrayElements(*info);
  return ElementsOf(*drive.ctx.FindVariable(drive.output));
}

ModulePathChoice::ModulePathChoice(const ModulePathDrive& drive) {
  const PackedLevel kOutput = OutputElements(drive);
  for (const PathDelay& pd : drive.mgr.GetPathDelays()) {
    if (!PathEndsAt(pd, drive.output)) continue;
    if (!drive.at_port && !PathStartsAtOneOf(pd, drive.sources)) continue;
    const Variable* source =
        drive.ctx.FindVariable(pd.inst_prefix + pd.src_port);
    paths_.push_back(
        {.delay = &pd,
         .source = source,
         .from = source == nullptr
                     ? SelectedBits{}
                     : SelectedBitsOf(pd.src_range, ElementsOf(*source)),
         .to = SelectedBitsOf(pd.dst_range, kOutput),
         .active = (pd.is_ifnone || ConditionalPathIsActive(pd, drive)) &&
                   EdgeSensitivePathIsActive(pd, source)});
  }
}

ModulePathDelay ModulePathChoice::DelayOf(std::optional<int64_t> output_bit,
                                          uint8_t slot,
                                          uint64_t moved_before) const {
  std::vector<PathCandidate> candidates;
  candidates.reserve(paths_.size());
  for (const Path& path : paths_) {
    if (output_bit && !path.to.Holds(*output_bit)) continue;
    candidates.push_back({.path = path.delay,
                          .last_transition_time = path.SourceTicks(output_bit),
                          .condition_true = path.active});
  }
  SettleIfnoneCandidates(candidates);
  const PathDelay* selected = SelectActivePath(candidates, slot);
  if (selected == nullptr) return {};
  const auto kPath = std::ranges::find(paths_, selected, &Path::delay);
  uint64_t source_ticks = kPath->SourceTicks(output_bit);
  if (selected->joins_bit_to_bit && source_ticks <= moved_before) {
    source_ticks = kPath->SourceTicks(std::nullopt);
  }
  const uint64_t kDelay = selected->delays[slot];
  return {
      .ticks = kDelay,
      .reject_limit = EffectivePulseLimit(selected->reject_limit[slot], kDelay),
      .error_limit = EffectivePulseLimit(selected->error_limit[slot], kDelay),
      .source_ticks = source_ticks};
}

static void WatchSourceVariable(Variable* var, SimContext& ctx, bool per_bit) {
  if (per_bit) {
    var->bit_change_ticks.assign(var->value.width, 0);
    var->bit_change_edges.assign(var->value.width, 0);
  }
  auto seen = std::make_shared<std::vector<Logic4Word>>(
      var->value.words, var->value.words + var->value.nwords);
  var->AddWatcher([var, &ctx, seen]() {
    bool changed = var->value.nwords != seen->size();
    for (uint32_t i = 0; !changed && i < var->value.nwords; ++i) {
      changed = var->value.words[i].aval != (*seen)[i].aval ||
                var->value.words[i].bval != (*seen)[i].bval;
    }
    if (changed) {
      const uint64_t kNow = ctx.CurrentTime().ticks;
      if (!var->bit_change_ticks.empty()) RecordChangedBits(*var, *seen, kNow);
      var->last_change_edge = LsbEdge(*seen, *var);
      seen->assign(var->value.words, var->value.words + var->value.nwords);
      var->last_change_ticks = kNow;
    }
    return false;
  });
}

void WatchModulePathSources(const SpecifyManager& mgr, SimContext& ctx) {
  std::unordered_map<std::string, bool> sources;
  for (const PathDelay& pd : mgr.GetPathDelays()) {
    bool& per_bit = sources[pd.inst_prefix + pd.src_port];
    per_bit = per_bit || pd.joins_bit_to_bit || !pd.src_select.empty();
  }
  for (const auto& [kQualified, kPerBit] : sources) {
    Variable* var = ctx.FindVariable(kQualified);
    if (var != nullptr) WatchSourceVariable(var, ctx, kPerBit);
  }
}

}  // namespace delta
