#include "simulator/module_path_lanes.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <vector>

#include "common/types.h"
#include "simulator/evaluation.h"
#include "simulator/module_path_delay.h"
#include "simulator/sim_context.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

namespace {

constexpr uint32_t kWordBits = 64;

PathLevel LevelOfBit(const Logic4Word& bit) {
  if (bit.bval == 0) return bit.aval == 0 ? PathLevel::kZero : PathLevel::kOne;
  return bit.aval == 0 ? PathLevel::kZ : PathLevel::kX;
}

void RecordMove(ModulePathMove& move, uint64_t now) {
  if (move.at == now) return;
  move = {.at = now, .before = move.at};
}

}  // namespace

struct ModulePathLanes::Step {
  const ModulePathDrive& drive;
  const ModulePathChoice& choice;
  uint64_t distributed_ticks;
  uint64_t now;
  uint64_t moved_before;

  ModulePathDelay DelayBetween(const Lane& lane, const Value& to) const {
    ModulePathDelay delay = choice.DelayOf(
        lane.output_bit, PathTransitionSlot(lane.Last().level, to.level),
        moved_before);
    if (drive.at_port) {
      delay.ticks -= std::min(delay.ticks, now - delay.source_ticks);
    }
    delay.ticks = SelectEffectivePathDelay(delay.ticks, distributed_ticks);
    return delay;
  }
};

bool ModulePathLanes::Value::SameAs(const Value& other) const {
  return bit.aval == other.bit.aval && bit.bval == other.bit.bval &&
         whole.SameValueAs(other.whole);
}

const ModulePathLanes::Value& ModulePathLanes::Lane::Last() const {
  return pending.empty() ? held : pending.back().value;
}

ModulePathLanes::Value ModulePathLanes::Lane::Read(
    const Logic4Vec& value) const {
  if (!output_bit) {
    return {.whole = value, .bit = {}, .level = PathLevelOf(value)};
  }
  const Logic4Word& word = value.words[value_bit / kWordBits];
  const uint32_t kShift = value_bit % kWordBits;
  const Logic4Word kBit{.aval = (word.aval >> kShift) & 1U,
                        .bval = (word.bval >> kShift) & 1U};
  return {.whole = {}, .bit = kBit, .level = LevelOfBit(kBit)};
}

bool ModulePathLanes::Lane::DecidedAt(uint64_t now) const {
  return pending.size() == 1 && pending.front().decided_at == now;
}

ModulePathLanes::ModulePathLanes(const ModulePathDrive& drive,
                                 const Logic4Vec& held,
                                 const std::optional<ModulePathBits>& bits) {
  const uint32_t kLanes = bits ? held.width : 1;
  lanes_.resize(kLanes);
  drive.moves.resize(kLanes);
  if (!bits) {
    lanes_.front().held = lanes_.front().Read(held);
    lanes_.front().value_width = held.width;
    return;
  }
  for (uint32_t i = 0; i < kLanes; ++i) {
    Lane& lane = lanes_[i];
    lane.output_bit = std::min(bits->output_low + i, bits->output_high);
    lane.value_bit = i;
    lane.held = lane.Read(held);
    lane.value_bit += bits->value_low;
    lane.value_width = bits->value_low + held.width;
  }
}

void ModulePathLanes::Follow(const ModulePathDrive& drive,
                             const ModulePathTarget& target) {
  const uint64_t kNow = drive.ctx.CurrentTime().ticks;
  std::optional<ModulePathChoice> choice;
  for (std::size_t i = 0; i < lanes_.size(); ++i) {
    Lane& lane = lanes_[i];
    const Value kTo = lane.Read(target.value);
    if (!lane.Last().SameAs(kTo)) {
      RecordMove(drive.moves[i], kNow);
    } else if (lane.DecidedAt(kNow)) {
      lane.pending.clear();
    } else {
      continue;
    }
    if (!choice) choice.emplace(drive);
    Schedule(lane, kTo,
             {.drive = drive,
              .choice = *choice,
              .distributed_ticks = target.distributed_ticks,
              .now = kNow,
              .moved_before = drive.moves[i].before});
  }
}

void ModulePathLanes::Schedule(Lane& lane, const Value& to, const Step& step) {
  while (!lane.pending.empty() && step.now < lane.pending.back().leaves_at) {
    lane.pending.pop_back();
  }
  while (!lane.Last().SameAs(to)) {
    const ModulePathDelay kDelay = step.DelayBetween(lane, to);
    Edge edge{.ticks = step.now + kDelay.ticks,
              .value = to,
              .leaves_at = step.now + step.distributed_ticks,
              .decided_at = std::nullopt};
    if (lane.pending.empty()) {
      edge.decided_at = step.now;
      lane.pending.push_back(edge);
      return;
    }
    if (PlaceBeside(lane, edge, kDelay, step)) return;
  }
}

bool ModulePathLanes::PlaceBeside(Lane& lane, const Edge& trailing,
                                  const ModulePathDelay& delay,
                                  const Step& step) {
  const ModulePathDrive& drive = step.drive;
  const PulseStyle kStyle = drive.mgr.ResolvePulseStyle(drive.output);
  const uint64_t kLeads = lane.pending.back().ticks;
  Edge settles = trailing;
  if (IsNegativePulse(kLeads, trailing.ticks)) {
    const NegativePulseSchedule kShown =
        ScheduleNegativePulse(drive.mgr.ResolveShowCancelled(drive.output),
                              kStyle, step.now, trailing.ticks);
    if (!kShown.force_x) {
      lane.pending.pop_back();
      return false;
    }
    LeadWithX(lane, kShown.x_time, drive.arena);
    settles.ticks = kLeads;
    lane.pending.push_back(settles);
    return true;
  }
  const PulseClassification kClass = ClassifyPulse(
      trailing.ticks - kLeads, delay.reject_limit, delay.error_limit);
  if (kClass == PulseClassification::kReject) {
    lane.pending.pop_back();
    return false;
  }
  if (kClass == PulseClassification::kForceX) {
    LeadWithX(lane, FilteredPulseLeadingXTime(kStyle, step.now, kLeads),
              drive.arena);
  }
  lane.pending.push_back(settles);
  return true;
}

void ModulePathLanes::LeadWithX(Lane& lane, uint64_t ticks, Arena& arena) {
  std::erase_if(lane.pending,
                [ticks](const Edge& edge) { return edge.ticks >= ticks; });
  lane.pending.push_back({.ticks = ticks,
                          .value = lane.Read(MakeAllX(arena, lane.value_width)),
                          .leaves_at = 0,
                          .decided_at = std::nullopt});
}

bool ModulePathLanes::Settled() const {
  return std::ranges::all_of(
      lanes_, [](const Lane& lane) { return lane.pending.empty(); });
}

uint64_t ModulePathLanes::NextTicks() const {
  uint64_t next = std::numeric_limits<uint64_t>::max();
  for (const Lane& lane : lanes_) {
    if (!lane.pending.empty())
      next = std::min(next, lane.pending.front().ticks);
  }
  return next;
}

bool ModulePathLanes::Release(uint64_t now) {
  bool released = false;
  for (Lane& lane : lanes_) {
    while (!lane.pending.empty() && lane.pending.front().ticks <= now) {
      lane.held = lane.pending.front().value;
      lane.pending.erase(lane.pending.begin());
      released = true;
    }
  }
  return released;
}

Logic4Vec ModulePathLanes::Place(const Logic4Vec& value, Arena& arena) const {
  if (!lanes_.front().output_bit) return lanes_.front().held.whole;
  Logic4Vec placed = OwnRhsWords(value, arena);
  for (const Lane& lane : lanes_) {
    Logic4Word& word = placed.words[lane.value_bit / kWordBits];
    const uint32_t kShift = lane.value_bit % kWordBits;
    word.aval =
        (word.aval & ~(uint64_t{1} << kShift)) | (lane.held.bit.aval << kShift);
    word.bval =
        (word.bval & ~(uint64_t{1} << kShift)) | (lane.held.bit.bval << kShift);
  }
  return placed;
}

}  // namespace delta
