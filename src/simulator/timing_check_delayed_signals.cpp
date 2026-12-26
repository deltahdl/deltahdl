#include "simulator/timing_check_delayed_signals.h"

#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_specify.h"
#include "simulator/evaluation.h"
#include "simulator/net.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/specify.h"
#include "simulator/specify_timing_check.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/terminal_select.h"
#include "simulator/variable.h"

namespace delta {
namespace {

struct DelayedCopy {
  std::string source;
  TerminalSelect select;
  std::string target;
  bool indexed = false;
  int64_t index = 0;
};

struct DelayedCopyPlan {
  std::vector<DelayedCopy> copies;
  std::map<std::string, bool> planned;

  void Add(const std::string& prefix, const std::string& signal,
           const TerminalSelect& select, const DelayedSignalTarget& target) {
    if (target.name.empty()) return;
    std::string key = prefix + target.name;
    if (target.indexed) key += "[" + std::to_string(target.index) + "]";
    if (planned[key]) return;
    planned[key] = true;
    copies.push_back({prefix + signal, select, prefix + target.name,
                      target.indexed, target.index});
  }
};

DelayedCopyPlan PlanCopies(const SpecifyManager& mgr) {
  DelayedCopyPlan plan;
  for (const TimingCheckEntry& e : mgr.GetTimingChecks()) {
    if (e.kind != TimingCheckKind::kSetuphold &&
        e.kind != TimingCheckKind::kRecrem) {
      continue;
    }
    plan.Add(e.inst_prefix, e.ref_signal, e.ref_select, e.delayed_ref);
    plan.Add(e.inst_prefix, e.data_signal, e.data_select, e.delayed_data);
  }
  return plan;
}

Logic4Vec CopiedValue(const Variable& src, const SelectedBits& bits,
                      Arena& arena) {
  if (bits.whole) return ExtractBitField(arena, src.value, 0, src.value.width);
  Logic4Vec out = EvalPartSelect(src.value, bits.low, bits.high, arena);
  if (bits.is_bit && !src.is_4state) CoerceTo2State(out);
  return out;
}

struct CopyTarget {
  Net* net = nullptr;
  Variable* shape = nullptr;
  bool indexed = false;
  int64_t index = 0;
  std::size_t slot = 0;
  bool has_slot = false;
};

Logic4Vec TargetValue(const CopyTarget& t, const Logic4Vec& value,
                      Arena& arena) {
  const Variable& shape = *t.shape;
  Logic4Vec out = MakeLogic4Vec(arena, shape.value.width);
  if (!t.indexed) {
    DepositBitField(out, 0, value, value.width);
    return out;
  }
  for (uint32_t w = 0; w < out.nwords; ++w) {
    out.words[w] =
        t.net != nullptr ? Logic4Word{0, ~0ULL} : shape.value.words[w];
  }
  const PackedLevel kElements = TerminalElementsOf(shape);
  if (kElements.range.Contains(t.index)) {
    DepositBitField(out,
                    static_cast<uint32_t>(kElements.range.OffsetOf(t.index)) *
                        kElements.elem_width,
                    value, kElements.elem_width);
  }
  return out;
}

void WriteCopy(CopyTarget& t, const Logic4Vec& value, SimContext& ctx,
               Arena& arena) {
  Logic4Vec out = TargetValue(t, value, arena);
  if (t.net == nullptr) {
    t.shape->value = out;
    t.shape->NotifyWatchers();
    return;
  }
  if (!t.has_slot) {
    t.slot = t.net->drivers.size();
    t.net->drivers.push_back(out);
    t.net->driver_strengths.push_back(DriverStrength{});
    t.has_slot = true;
  } else {
    t.net->drivers[t.slot] = out;
  }
  t.net->Resolve(arena, &ctx.GetScheduler());
}

void InstallCopy(const DelayedCopy& copy, uint64_t delay, SimContext& ctx,
                 Arena& arena) {
  Variable* src = ctx.FindVariable(copy.source);
  if (src == nullptr) return;
  auto target = std::make_shared<CopyTarget>();
  target->net = ctx.FindNet(copy.target);
  target->shape = target->net != nullptr ? target->net->resolved
                                         : ctx.FindVariable(copy.target);
  if (target->shape == nullptr) return;
  target->indexed = copy.indexed;
  target->index = copy.index;
  const SelectedBits kBits =
      SelectedBitsOf(copy.select, TerminalElementsOf(*src));
  WriteCopy(*target, CopiedValue(*src, kBits, arena), ctx, arena);
  src->AddWatcher([src, kBits, target, delay, &ctx, &arena]() {
    Logic4Vec value = CopiedValue(*src, kBits, arena);
    if (delay == 0) {
      WriteCopy(*target, value, ctx, arena);
      return false;
    }
    auto* event = ctx.GetScheduler().GetEventPool().Acquire();
    event->callback = [target, value, &ctx, &arena]() {
      WriteCopy(*target, value, ctx, arena);
    };
    ctx.GetScheduler().ScheduleEvent(SimTime{ctx.CurrentTime().ticks + delay},
                                     Region::kActive, event);
    return false;
  });
}

}  // namespace

void DriveTimingCheckDelayedSignals(const SpecifyManager& mgr, SimContext& ctx,
                                    Arena& arena) {
  DelayedCopyPlan plan = PlanCopies(mgr);
  for (const DelayedCopy& copy : plan.copies) {
    InstallCopy(copy, mgr.TimingCheckSignalDelay(copy.source), ctx, arena);
  }
}

}  // namespace delta
