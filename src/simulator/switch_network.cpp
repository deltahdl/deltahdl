#include "simulator/switch_network.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/evaluation.h"
#include "simulator/net.h"
#include "simulator/net_trireg.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

namespace {

bool IsNonresistiveBidir(BidirSwitchKind kind) {
  return kind == BidirSwitchKind::kTran || kind == BidirSwitchKind::kTranif0 ||
         kind == BidirSwitchKind::kTranif1;
}

}  // namespace

bool BidirSwitchConducts(BidirSwitchKind kind, Logic4Word control) {
  uint8_t c_aval = control.aval & 1U;
  uint8_t c_bval = control.bval & 1U;
  bool is_one = (c_aval == 1 && c_bval == 0);
  bool is_zero = (c_aval == 0 && c_bval == 0);
  switch (kind) {
    case BidirSwitchKind::kTran:
    case BidirSwitchKind::kRtran:
      return true;
    case BidirSwitchKind::kTranif1:
    case BidirSwitchKind::kRtranif1:
      return is_one;
    case BidirSwitchKind::kTranif0:
    case BidirSwitchKind::kRtranif0:
      return is_zero;
  }
  return false;
}

bool BidirSwitchControlIsUnknown(BidirSwitchKind kind, Logic4Word control) {
  if (kind == BidirSwitchKind::kTran || kind == BidirSwitchKind::kRtran) {
    return false;
  }
  return (control.bval & 1U) != 0;
}

uint64_t BidirSwitchTurnOnDelay(const BidirSwitchDelaySpec& spec) {
  return spec.has_turn_on ? spec.turn_on : 0;
}

uint64_t BidirSwitchTurnOffDelay(const BidirSwitchDelaySpec& spec) {
  if (spec.has_turn_off) return spec.turn_off;
  if (spec.has_turn_on) return spec.turn_on;
  return 0;
}

uint64_t BidirSwitchBuiltinControlXZDelay(const BidirSwitchDelaySpec& spec) {
  if (spec.has_turn_off)
    return spec.turn_on < spec.turn_off ? spec.turn_on : spec.turn_off;
  if (spec.has_turn_on) return spec.turn_on;
  return 0;
}

namespace {

struct GroupGuard {
  bool active = false;
  bool dirty = false;
  const Net* resolving = nullptr;
};

GroupGuard& Guard() {
  static GroupGuard guard;
  return guard;
}

bool LinkConducts(const SwitchLink& link) {
  if (link.other == nullptr || link.sw == nullptr) return false;
  if (link.sw->state == BidirSwitchState::kOn) return true;
  return link.sw->state == BidirSwitchState::kUnknown &&
         !link.sw->user_defined_nets;
}

std::vector<Net*> SwitchGroupOf(Net& start) {
  std::vector<Net*> members{&start};
  for (size_t i = 0; i < members.size(); ++i) {
    for (const SwitchLink& link : members[i]->switch_links) {
      if (link.other != nullptr && std::find(members.begin(), members.end(),
                                             link.other) == members.end()) {
        members.push_back(link.other);
      }
    }
  }
  return members;
}

using BitPairs = std::vector<std::pair<uint32_t, uint32_t>>;

struct Reached {
  Net* net;
  size_t from;
  const SwitchLink* link;
  std::optional<BitPairs> bits;
};

std::optional<BitPairs> ComposeBits(const std::optional<BitPairs>& bits,
                                    const SwitchLink& link) {
  if (link.bit_map == nullptr) return bits;
  if (!bits) return *link.bit_map;
  BitPairs composed;
  for (const auto& [kMine, kAt] : *bits) {
    for (const auto& [kFrom, kTo] : *link.bit_map) {
      if (kFrom == kAt) composed.emplace_back(kMine, kTo);
    }
  }
  return composed;
}

bool JoinsBitsToThemselves(const BitPairs& bits) {
  return std::all_of(bits.begin(), bits.end(),
                     [](const auto& p) { return p.first == p.second; });
}

void ReachAcross(std::vector<Reached>& reached, size_t i,
                 const SwitchLink& link, const Net& member) {
  std::optional<BitPairs> bits = ComposeBits(reached[i].bits, link);
  if (bits && (bits->empty() ||
               (link.other == &member && JoinsBitsToThemselves(*bits)))) {
    return;
  }
  bool seen = std::any_of(reached.begin(), reached.end(),
                          [&link, &bits](const Reached& r) {
                            return r.net == link.other && r.bits == bits;
                          });
  if (!seen) reached.push_back({link.other, i, &link, std::move(bits)});
}

std::vector<Reached> ReachAcrossConducting(Net& member) {
  std::vector<Reached> reached{{&member, 0, nullptr, std::nullopt}};
  for (size_t i = 0; i < reached.size(); ++i) {
    for (const SwitchLink& link : reached[i].net->switch_links) {
      if (!LinkConducts(link)) continue;
      ReachAcross(reached, i, link, member);
    }
  }
  return reached;
}

Logic4Vec ConstantOf(uint32_t width, bool one, Arena& arena) {
  Logic4Vec v = MakeLogic4Vec(arena, width);
  for (uint32_t w = 0; w < v.nwords; ++w) {
    v.words[w].aval = one ? WordMaskWithinWidth(width, w) : 0;
    v.words[w].bval = 0;
  }
  return v;
}

void OwnSources(const Net& net, Arena& arena, std::vector<Logic4Vec>& values,
                std::vector<DriverStrength>& strengths) {
  values = net.drivers;
  strengths = net.driver_strengths;
  strengths.resize(values.size());
  uint32_t width = net.resolved->value.width;
  auto add = [&](bool one, Strength level) {
    values.push_back(ConstantOf(width, one, arena));
    strengths.push_back({level, level});
  };
  if (net.type == NetType::kSupply0) add(false, Strength::kSupply);
  if (net.type == NetType::kSupply1) add(true, Strength::kSupply);
  if (net.type == NetType::kTri0) add(false, Strength::kPull);
  if (net.type == NetType::kTri1) add(true, Strength::kPull);
  if (net.type == NetType::kTrireg) {
    values.push_back(TriregStoredCharge(net, arena));
    strengths.push_back({net.charge_strength, net.charge_strength});
  }
}

DriverStrength ReduceAcross(DriverStrength ds, const SwitchLink& link) {
  if (link.sw->user_defined_nets || link.sw->is_alias) return ds;
  Strength (*reduce)(Strength) = IsNonresistiveBidir(link.sw->kind)
                                     ? &ReduceNonresistive
                                     : &ReduceResistive;
  return {reduce(ds.s0), reduce(ds.s1)};
}

void AppendThroughUnknown(Net& member, const Logic4Vec& v, DriverStrength ds,
                          bool charge, Arena& arena) {
  Logic4Vec parts[3] = {MakeLogic4Vec(arena, v.width),
                        MakeLogic4Vec(arena, v.width),
                        MakeLogic4Vec(arena, v.width)};
  bool any[3] = {false, false, false};
  for (uint32_t w = 0; w < v.nwords; ++w) {
    uint64_t mask = WordMaskWithinWidth(v.width, w);
    uint64_t a = v.words[w].aval;
    uint64_t b = v.words[w].bval;
    uint64_t bits[3] = {~a & ~b & mask, a & ~b & mask, a & b & mask};
    for (int k = 0; k < 3; ++k) {
      parts[k].words[w] = {bits[k], mask};
      any[k] = any[k] || bits[k] != 0;
    }
  }
  DriverStrength sides[3] = {
      {ds.s0, Strength::kHighz}, {Strength::kHighz, ds.s1}, ds};
  for (int k = 0; k < 3; ++k) {
    if (!any[k]) continue;
    member.switch_drivers.push_back(parts[k]);
    member.switch_strengths.push_back(sides[k]);
    member.switch_charges.push_back(charge);
  }
}

Logic4Vec ArrivingValue(const Logic4Vec& value,
                        const std::optional<BitPairs>& bits, uint32_t width,
                        Arena& arena) {
  if (!bits) return ResizeToWidth(value, width, arena);
  Logic4Vec v = MakeAllHighZ(arena, width);
  for (const auto& [kMine, kTheirs] : *bits)
    DepositBitField(v, kMine, ExtractBitField(arena, value, kTheirs, 1), 1);
  return v;
}

void AppendReachedSources(Net& member, const std::vector<Reached>& reached,
                          size_t j, Arena& arena) {
  std::vector<Logic4Vec> values;
  std::vector<DriverStrength> strengths;
  OwnSources(*reached[j].net, arena, values, strengths);
  uint32_t width = member.resolved->value.width;
  const size_t kDrives =
      values.size() - (reached[j].net->type == NetType::kTrireg ? 1 : 0);
  for (size_t d = 0; d < values.size(); ++d) {
    DriverStrength ds = strengths[d];
    const bool kCharge = d >= kDrives;
    bool unknown = false;
    for (size_t k = j; reached[k].link != nullptr; k = reached[k].from) {
      ds = ReduceAcross(ds, *reached[k].link);
      unknown =
          unknown || reached[k].link->sw->state == BidirSwitchState::kUnknown;
    }
    Logic4Vec v = ArrivingValue(values[d], reached[j].bits, width, arena);
    if (unknown) {
      AppendThroughUnknown(member, v, ds, kCharge, arena);
    } else {
      member.switch_drivers.push_back(v);
      member.switch_strengths.push_back(ds);
      member.switch_charges.push_back(kCharge);
    }
  }
}

void GatherSwitchDrivers(Net& member, Arena& arena) {
  member.switch_drivers.clear();
  member.switch_strengths.clear();
  member.switch_charges.clear();
  if (member.resolved == nullptr) return;
  std::vector<Reached> reached = ReachAcrossConducting(member);
  for (size_t j = 1; j < reached.size(); ++j) {
    if (reached[j].net->resolved == nullptr) continue;
    AppendReachedSources(member, reached, j, arena);
  }
}

bool CarriesItsOwnSource(const Net& net) {
  return net.type == NetType::kSupply0 || net.type == NetType::kSupply1 ||
         net.type == NetType::kTri0 || net.type == NetType::kTri1 ||
         net.type == NetType::kTrireg;
}

void LeaveUndriven(Net& net, Arena& arena) {
  Variable& var = *net.resolved;
  if (var.WholeIsForced()) return;
  net.resolved_strength = NetStrength{};
  net.bit_strengths.clear();
  Logic4Vec z = MakeAllHighZ(arena, var.value.width);
  for (const auto& part : var.held_parts) {
    const ProcContAssignWindow& window = part.window;
    DepositBitField(z, window.dst_lo,
                    ExtractBitField(arena, var.forced_value, window.dst_lo,
                                    window.dst_width),
                    window.dst_width);
  }
  Logic4Vec& v = var.value;
  bool unchanged = true;
  for (uint32_t w = 0; w < v.nwords; ++w) {
    uint64_t mask = WordMaskWithinWidth(v.width, w);
    unchanged = unchanged &&
                ((v.words[w].aval ^ z.words[w].aval) & mask) == 0 &&
                ((v.words[w].bval ^ z.words[w].bval) & mask) == 0;
  }
  if (unchanged) return;
  v = z;
  var.NotifyWatchers();
}

void ResolveMember(Net& member, Arena& arena, Scheduler* sched) {
  if (member.resolved == nullptr) return;
  if (member.drivers.empty() && member.switch_drivers.empty() &&
      !CarriesItsOwnSource(member)) {
    LeaveUndriven(member, arena);
    return;
  }
  Guard().resolving = &member;
  std::vector<uint64_t> charge_before = member.charge_since;
  member.Resolve(arena, sched);
  Guard().resolving = nullptr;
  if (member.charge_since != charge_before) Guard().dirty = true;
}

constexpr int kMaxGroupPasses = 8;

}  // namespace

uint8_t BidirSwitchStateFor(BidirSwitchKind kind, Logic4Word control) {
  if (BidirSwitchControlIsUnknown(kind, control)) {
    return BidirSwitchState::kUnknown;
  }
  return BidirSwitchConducts(kind, control) ? BidirSwitchState::kOn
                                            : BidirSwitchState::kOff;
}

bool ResolveSwitchGroup(Net& net, Arena& arena, Scheduler* sched) {
  GroupGuard& guard = Guard();
  if (guard.resolving == &net) return false;
  if (guard.active) {
    guard.dirty = true;
    return false;
  }
  guard.active = true;
  std::vector<Net*> members = SwitchGroupOf(net);
  for (int pass = 0; pass < kMaxGroupPasses; ++pass) {
    guard.dirty = false;
    for (Net* member : members) GatherSwitchDrivers(*member, arena);
    for (Net* member : members) ResolveMember(*member, arena, sched);
    if (!guard.dirty) break;
  }
  guard.active = false;
  return true;
}

}  // namespace delta
