#include "simulator/clocking.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/deferred_caller.h"
#include "simulator/evaluation.h"
#include "simulator/instance_prefix_override.h"
#include "simulator/process.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_name_tables.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"
#include "simulator/virtual_interface.h"

namespace delta {

Region SynchronousDriveRegion() { return Region::kReNBA; }

SimTime SynchronousDriveEffectiveTime(SimTime now, bool event_now,
                                      SimTime next_event_time, SimTime skew) {
  SimTime governing_event = event_now ? now : next_event_time;
  return governing_event + skew;
}

ClockingValue ClockingValue::Of(const Logic4Vec& v) {
  ClockingValue held;
  held.width = v.width;
  held.words.assign(v.words, v.words + v.nwords);
  return held;
}

Logic4Vec ClockingValue::ToVec(Arena& arena) const {
  Logic4Vec v = MakeLogic4Vec(arena, width);
  for (uint32_t i = 0; i < v.nwords && i < words.size(); ++i)
    v.words[i] = words[i];
  return v;
}

std::string ClockingSignalName(std::string_view inst_prefix,
                               std::string_view signal_name) {
  return std::string(inst_prefix) + std::string(signal_name);
}

static Variable* FindInBlockInstance(std::string_view inst_prefix,
                                     std::string_view path, SimContext& ctx) {
  {
    InstancePrefixOverride at_root(ctx.InstancePrefixOverride(), "");
    if (auto* var = ctx.FindVariable(ClockingSignalName(inst_prefix, path))) {
      return var;
    }
  }
  if (path.find('.') == std::string_view::npos) return nullptr;
  InstancePrefixOverride in_block(ctx.InstancePrefixOverride(), inst_prefix);
  return ctx.FindVariable(path);
}

void ClockingManager::Register(ClockingBlock block) {
  name_index_[block.name] = blocks_.size();
  blocks_.push_back(std::move(block));
}

const ClockingBlock* ClockingManager::Find(std::string_view name) const {
  auto it = name_index_.find(name);
  if (it != name_index_.end()) return &blocks_[it->second];
  auto alias = block_aliases_.find(std::string(name));
  return alias != block_aliases_.end() ? Find(alias->second) : nullptr;
}

std::string_view ClockingManager::DefaultClockingFor(
    const SimContext& ctx) const {
  const std::string kPrefix = ctx.ActiveInstancePrefix();
  auto it = scope_default_clocking_.find(kPrefix);
  if (it != scope_default_clocking_.end()) return it->second;
  for (const std::string& scope : ctx.NestedDeclOuterScopes(kPrefix)) {
    it = scope_default_clocking_.find(scope);
    if (it != scope_default_clocking_.end()) return it->second;
  }
  return default_clocking_;
}

const ClockingBlock* ClockingManager::FindInScope(std::string_view name,
                                                  const SimContext& ctx) const {
  const std::string kInstPrefix = ctx.ActiveInstancePrefix();
  if (const Process* proc = ctx.CurrentProcess()) {
    for (const std::string& key :
         GenerateBlockKeys(kInstPrefix, proc->gen_prefixes, name)) {
      if (const auto* block = Find(key)) return block;
    }
  }
  if (const auto* block = Find(kInstPrefix + std::string(name))) return block;
  if (const auto* block = Find(name)) return block;
  return Find(ctx.RootedStorageKey(name));
}

SimTime ClockingManager::GetOutputSkew(std::string_view block_name,
                                       std::string_view signal_name) const {
  const auto* block = Find(block_name);
  const auto* sig = FindSignal(*block, signal_name);
  if (sig != nullptr && sig->skew.ticks != 0) return sig->skew;
  return block->default_output_skew;
}

static bool CheckClockEdge(uint64_t prev, uint64_t cur, Edge edge) {
  if (edge == Edge::kPosedge) return prev == 0 && cur == 1;
  if (edge == Edge::kNegedge) return prev == 1 && cur == 0;
  return prev != cur;
}

namespace {

class InsideBlock {
 public:
  InsideBlock(const ClockingBlock& block, SimContext& ctx)
      : prefix_(ctx.InstancePrefixOverride(), block.inst_prefix),
        scope_(block.scope.get(), ctx) {}

 private:
  InstancePrefixOverride prefix_;
  CallerStandIn scope_;
};

struct ClockWatch {
  std::string block_name;
  Variable* clk_var = nullptr;
  std::shared_ptr<uint64_t> last_clock;
};

}  // namespace

static bool ClockIffHolds(const ClockingBlock& block, SimContext& ctx) {
  if (block.clock_iff == nullptr) return true;
  InsideBlock in_block(block, ctx);
  return EvalExpr(block.clock_iff, ctx, ctx.GetArena()).IsTruthy();
}

static Logic4Vec PresentValue(const ClockingBlock& block,
                              const ClockingSignal& sig, SimContext& ctx) {
  if (sig.variable != nullptr) return sig.variable->value;
  InsideBlock in_block(block, ctx);
  return EvalExpr(sig.target_expr, ctx, ctx.GetArena());
}

static ClockingValue SampleOf(const ClockingManager* mgr,
                              const ClockingBlock& block,
                              const ClockingSignal& sig, SimContext& ctx) {
  const ClockingValue* recorded = nullptr;
  if (sig.sample_edge != Edge::kNone) {
    recorded = mgr->EdgeSample(block.name, sig.signal_name);
  } else if (sig.is_one_step_skew) {
    recorded = mgr->PrevStepValue(block.name, sig.signal_name);
  } else if (sig.skew.ticks > 0) {
    SimTime now = ctx.CurrentTime();
    SimTime at{now.ticks > sig.skew.ticks ? now.ticks - sig.skew.ticks : 0};
    recorded = mgr->ValueAtTime(block.name, sig.signal_name, at);
  }
  return recorded != nullptr ? *recorded
                             : ClockingValue::Of(PresentValue(block, sig, ctx));
}

static bool SampledInThisPass(const ClockingSignal& sig, bool only_zero_skew) {
  if (sig.direction != ClockingDir::kInput &&
      sig.direction != ClockingDir::kInout) {
    return false;
  }
  return sig.is_explicit_zero_skew == only_zero_skew;
}

static void SampleBlockInputs(ClockingManager* mgr, const ClockingBlock& block,
                              SimContext& ctx, bool only_zero_skew) {
  for (const auto& sig : block.signals) {
    if (!SampledInThisPass(sig, only_zero_skew)) continue;
    mgr->SampleInputValue(block.name, sig.signal_name,
                          SampleOf(mgr, block, sig, ctx));
  }
}

static void FireClockingEvent(ClockingManager* mgr, const ClockingBlock& block,
                              SimContext& ctx, Scheduler& sched) {
  SampleBlockInputs(mgr, block, ctx, false);
  auto* ev = sched.GetEventPool().Acquire();
  ev->callback = [mgr, name = std::string(block.name), &ctx, &sched]() {
    SampleBlockInputs(mgr, *mgr->Find(name), ctx, true);
    mgr->MarkBlockEventTime(name, sched.CurrentTime());
    mgr->NotifyBlockEvent(name);
    mgr->InvokeEdgeCallbacks(name);
  };
  sched.ScheduleEvent(sched.CurrentTime(), Region::kObserved, ev);
}

static void RecordEdgeSkewedInputs(ClockingManager* mgr,
                                   const ClockingBlock& block, uint64_t prev,
                                   uint64_t cur, SimContext& ctx) {
  for (const auto& sig : block.signals) {
    if (sig.sample_edge == Edge::kNone ||
        !CheckClockEdge(prev, cur, sig.sample_edge)) {
      continue;
    }
    mgr->RecordEdgeSample(block.name, sig.signal_name,
                          ClockingValue::Of(PresentValue(block, sig, ctx)));
  }
}

static void RegisterClockWatcher(ClockingManager* mgr, const ClockWatch& watch,
                                 SimContext& ctx, Scheduler& sched) {
  Variable* clk_var = watch.clk_var;
  clk_var->AddWatcher([mgr, watch, &ctx, &sched]() {
    const ClockingBlock& block = *mgr->Find(watch.block_name);
    uint64_t cur = watch.clk_var->value.ToUint64() & 1U;
    RecordEdgeSkewedInputs(mgr, block, *watch.last_clock, cur, ctx);
    bool fired = (watch.clk_var->is_event ||
                  CheckClockEdge(*watch.last_clock, cur, block.clock_edge)) &&
                 ClockIffHolds(block, ctx);
    *watch.last_clock = cur;
    if (fired) FireClockingEvent(mgr, block, ctx, sched);
    RegisterClockWatcher(mgr, watch, ctx, sched);
    return true;
  });
}

void ClockingManager::RecordStepValues(SimContext& ctx) {
  for (const auto& block : blocks_) {
    for (const auto& sig : block.signals) {
      if (sig.direction == ClockingDir::kOutput) continue;
      SampleKey key{std::string(block.name), std::string(sig.signal_name)};
      if (sig.is_one_step_skew) {
        prev_step_values_[std::move(key)] =
            ClockingValue::Of(PresentValue(block, sig, ctx));
      } else if (sig.skew.ticks > 0) {
        RecordHistory(step_history_[std::move(key)], ctx.CurrentTime(),
                      ClockingValue::Of(PresentValue(block, sig, ctx)),
                      history_reach_);
      }
    }
  }
}

void ClockingManager::RecordHistory(
    std::vector<std::pair<SimTime, ClockingValue>>& history, SimTime now,
    ClockingValue value, SimTime reach) {
  if (!history.empty() && history.back().first == now) {
    history.back().second = std::move(value);
  } else {
    history.emplace_back(now, std::move(value));
  }
  uint64_t cutoff = now.ticks > reach.ticks ? now.ticks - reach.ticks : 0;
  size_t keep_from = 0;
  while (keep_from + 1 < history.size() &&
         history[keep_from + 1].first.ticks <= cutoff) {
    ++keep_from;
  }
  if (keep_from > 0) {
    history.erase(history.begin(),
                  history.begin() + static_cast<std::ptrdiff_t>(keep_from));
  }
}

const ClockingValue* ClockingManager::ValueAtTime(std::string_view block_name,
                                                  std::string_view signal_name,
                                                  SimTime t) const {
  auto it =
      step_history_.find({std::string(block_name), std::string(signal_name)});
  if (it == step_history_.end()) return nullptr;
  const ClockingValue* found = &it->second.front().second;
  for (const auto& [kTime, kValue] : it->second) {
    if (kTime.ticks > t.ticks) break;
    found = &kValue;
  }
  return found;
}

const ClockingValue* ClockingManager::PrevStepValue(
    std::string_view block_name, std::string_view signal_name) const {
  auto it = prev_step_values_.find(
      {std::string(block_name), std::string(signal_name)});
  return it != prev_step_values_.end() ? &it->second : nullptr;
}

static bool SpellsAPath(const Expr* expr) {
  if (expr->kind == ExprKind::kIdentifier) return true;
  if (expr->kind == ExprKind::kMemberAccess) return SpellsAPath(expr->lhs);
  return expr->kind == ExprKind::kSelect && expr->index_end == nullptr &&
         expr->index->kind == ExprKind::kIntegerLiteral &&
         SpellsAPath(expr->base);
}

static void BindSignal(ClockingSignal& sig, SimContext& ctx) {
  if (sig.target_expr == nullptr) {
    auto* name = ctx.GetArena().Create<Expr>();
    name->kind = ExprKind::kIdentifier;
    name->text = sig.signal_name;
    sig.target_expr = name;
  }
  if (!SpellsAPath(sig.target_expr)) return;
  std::string path;
  BuildLhsName(sig.target_expr, path);
  sig.variable = ctx.FindVariable(path);
}

void ClockingManager::Attach(SimContext& ctx, Scheduler& sched) {
  for (ClockingBlock& block : blocks_) {
    InsideBlock in_block(block, ctx);
    for (ClockingSignal& sig : block.signals) {
      BindSignal(sig, ctx);
      if (sig.direction != ClockingDir::kOutput && !sig.is_one_step_skew &&
          sig.skew.ticks > history_reach_.ticks) {
        history_reach_ = sig.skew;
      }
    }
  }
  for (const auto& block : blocks_) {
    auto* clk_var =
        FindInBlockInstance(block.inst_prefix, block.clock_signal, ctx);
    if (!clk_var) continue;
    auto last_clock =
        std::make_shared<uint64_t>(clk_var->value.ToUint64() & 1U);
    RegisterClockWatcher(
        this, ClockWatch{std::string(block.name), clk_var, last_clock}, ctx,
        sched);
  }
  CreateSampleVariables(ctx);
  sched.AddPostTimestepCallback([this, &ctx]() { RecordStepValues(ctx); });
}

void ClockingManager::RecordEdgeSample(std::string_view block_name,
                                       std::string_view signal_name,
                                       ClockingValue value) {
  edge_samples_[{std::string(block_name), std::string(signal_name)}] =
      std::move(value);
}

const ClockingValue* ClockingManager::EdgeSample(
    std::string_view block_name, std::string_view signal_name) const {
  auto it =
      edge_samples_.find({std::string(block_name), std::string(signal_name)});
  return it != edge_samples_.end() ? &it->second : nullptr;
}

static bool WriteDrivenValue(Variable* var, const ClockingValue& held) {
  bool changed = false;
  for (uint32_t i = 0; i < var->value.nwords; ++i) {
    Logic4Word w = i < held.words.size() ? held.words[i] : Logic4Word{};
    uint64_t mask = WordMaskWithinWidth(var->value.width, i);
    w.aval &= mask;
    w.bval = var->is_4state ? (w.bval & mask) : 0;
    if (!var->is_4state)
      w.aval &= ~(held.words.size() > i ? held.words[i].bval : 0);
    Logic4Word& cur = var->value.words[i];
    changed |= cur.aval != w.aval || cur.bval != w.bval;
    cur = w;
  }
  return changed;
}

void ClockingManager::SampleInputValue(std::string_view block_name,
                                       std::string_view signal_name,
                                       ClockingValue value) {
  SampleKey key{std::string(block_name), std::string(signal_name)};
  auto it = sample_vars_.find(key);
  Variable* held = it != sample_vars_.end() ? it->second : nullptr;
  bool changed = held != nullptr && WriteDrivenValue(held, value);
  sampled_values_[std::move(key)] = std::move(value);
  if (changed) held->NotifyWatchers();
}

const ClockingValue* ClockingManager::GetSampledVec(
    std::string_view block_name, std::string_view signal_name) const {
  auto it =
      sampled_values_.find({std::string(block_name), std::string(signal_name)});
  return it != sampled_values_.end() ? &it->second : nullptr;
}

void ClockingManager::ScheduleOutputDrive(const ClockvarDrive& drive,
                                          SimContext& ctx, Scheduler& sched) {
  const ClockingBlock* block = Find(drive.block_name);
  const ClockingSignal* sig = FindSignal(*block, drive.signal_name);
  auto skew = GetOutputSkew(drive.block_name, drive.signal_name);
  auto now = sched.CurrentTime();
  bool event_now = DidBlockEventOccurAt(drive.block_name, now);
  auto drive_time = SynchronousDriveEffectiveTime(now, event_now, now, skew);
  Variable* edge_clock =
      sig->drive_edge != Edge::kNone
          ? FindInBlockInstance(block->inst_prefix, block->clock_signal, ctx)
          : nullptr;
  const Expr* target = drive.target;
  if (target == nullptr && sig->variable == nullptr) target = sig->target_expr;
  auto* ev = sched.GetEventPool().Acquire();
  if (target != nullptr) {
    ev->callback = [target, block, value = drive.value, &ctx]() {
      InsideBlock in_block(*block, ctx);
      Arena& arena = ctx.GetArena();
      PerformBlockingAssign(target, value.ToVec(arena), ctx, arena);
    };
  } else {
    ev->callback = [var = sig->variable, value = drive.value]() {
      if (WriteDrivenValue(var, value)) var->NotifyWatchers();
    };
  }
  ScheduleDriveEvent({edge_clock, sig->drive_edge, drive_time}, ev, sched);
}

void ClockingManager::ScheduleDriveEvent(const DriveEdge& when, Event* ev,
                                         Scheduler& sched) {
  Variable* clk = when.clock;
  if (clk == nullptr) {
    sched.ScheduleEvent(when.drive_time, SynchronousDriveRegion(), ev);
    return;
  }
  auto last = std::make_shared<uint64_t>(clk->value.ToUint64() & 1U);
  clk->AddWatcher([clk, last, edge = when.edge, ev, &sched]() {
    uint64_t cur = clk->value.ToUint64() & 1U;
    bool hit = CheckClockEdge(*last, cur, edge);
    *last = cur;
    if (!hit) return false;
    sched.ScheduleEvent(sched.CurrentTime(), SynchronousDriveRegion(), ev);
    return true;
  });
}

void ClockingManager::ScheduleCycleDelayedDrive(const ClockvarDrive& drive,
                                                SimContext& ctx,
                                                Scheduler& sched) {
  std::string_view block_name = drive.block_name;
  uint32_t cycles = drive.cycles;
  SimTime start = sched.CurrentTime();
  bool event_now = DidBlockEventOccurAt(block_name, start);
  if (cycles == 0 && event_now) {
    ScheduleOutputDrive(drive, ctx, sched);
    return;
  }
  uint32_t remaining = event_now ? cycles : cycles + 1;
  RegisterEdgeWait(block_name, [this, drive, remaining, start, event_now, &ctx,
                                &sched]() mutable {
    if (event_now && sched.CurrentTime() == start) return true;
    if (--remaining > 0) return true;
    ScheduleOutputDrive(drive, ctx, sched);
    return false;
  });
}

void ClockingManager::SetBlockEventVar(std::string_view block_name,
                                       Variable* var) {
  block_event_vars_[block_name] = var;
}

bool ClockingManager::IsBlockEventVar(const Variable* var) const {
  return std::ranges::any_of(block_event_vars_, [var](const auto& entry) {
    return entry.second == var;
  });
}

void ClockingManager::NotifyBlockEvent(std::string_view block_name) {
  auto it = block_event_vars_.find(block_name);
  if (it != block_event_vars_.end()) {
    it->second->NotifyWatchers();
  }
}

void ClockingManager::RegisterEdgeWait(std::string_view block_name,
                                       EdgeCallback wait) {
  edge_callbacks_[std::string(block_name)].push_back(std::move(wait));
}

void ClockingManager::MarkBlockEventTime(std::string_view block_name,
                                         SimTime t) {
  last_event_time_[std::string(block_name)] = t;
}

bool ClockingManager::DidBlockEventOccurAt(std::string_view block_name,
                                           SimTime t) const {
  auto it = last_event_time_.find(std::string(block_name));
  if (it == last_event_time_.end()) return false;
  return it->second == t;
}

bool ClockingManager::ZeroCycleDelayProceeds(std::string_view block_name,
                                             SimTime now) const {
  return DidBlockEventOccurAt(block_name, now);
}

void ClockingManager::InvokeEdgeCallbacks(std::string_view block_name) {
  std::string key(block_name);
  auto it = edge_callbacks_.find(key);
  if (it == edge_callbacks_.end() || it->second.empty()) return;
  std::vector<EdgeCallback> waiting = std::move(it->second);
  it->second.clear();
  std::vector<EdgeCallback> kept;
  for (auto& cb : waiting) {
    if (cb()) kept.push_back(std::move(cb));
  }
  auto& registered = edge_callbacks_[key];
  for (auto& cb : registered) kept.push_back(std::move(cb));
  registered = std::move(kept);
}

const ClockingSignal* ClockingManager::FindSignal(
    const ClockingBlock& block, std::string_view signal_name) const {
  for (const auto& sig : block.signals) {
    if (sig.signal_name == signal_name) return &sig;
  }
  return nullptr;
}

Variable* ClockingManager::ClockvarVariable(const ClockingBlock& block,
                                            std::string_view signal_name,
                                            SimContext& ctx) const {
  const auto* sig = FindSignal(block, signal_name);
  if (!sig) return nullptr;
  auto held =
      sample_vars_.find({std::string(block.name), std::string(signal_name)});
  if (held != sample_vars_.end()) return held->second;
  return FindInBlockInstance(block.inst_prefix, sig->signal_name, ctx);
}

const ClockingBlock* ResolveClockingBlockOf(const Expr* block_expr,
                                            SimContext& ctx) {
  auto* mgr = ctx.GetClockingManager();
  if (mgr == nullptr) return nullptr;
  if (block_expr->kind == ExprKind::kIdentifier) {
    return mgr->FindInScope(block_expr->text, ctx);
  }
  if (block_expr->kind != ExprKind::kMemberAccess ||
      block_expr->is_scope_resolution) {
    return nullptr;
  }
  VirtualInterfaceBase base =
      ResolveVirtualInterfaceBaseExpr(block_expr->lhs, ctx, ctx.GetArena());
  if (base.is_virtual_interface) {
    return mgr->Find(
        VirtualInterfaceComponentName(base.handle, block_expr->rhs->text, ctx));
  }
  std::string path;
  BuildLhsName(block_expr, path);
  return mgr->FindInScope(path, ctx);
}

void ClockingManager::CreateSampleVariables(SimContext& ctx) {
  for (const auto& block : blocks_) {
    for (const auto& sig : block.signals) {
      if (sig.direction == ClockingDir::kOutput) continue;
      const Logic4Vec kNow = PresentValue(block, sig, ctx);
      auto* key = ctx.GetArena().Create<std::string>(
          SampleVariableName(block.name, sig.signal_name));
      auto* held = ctx.CreateVariable(*key, kNow.width);
      held->value = MakeLogic4Vec(ctx.GetArena(), kNow.width);
      held->is_4state = sig.variable == nullptr || sig.variable->is_4state;
      WriteDrivenValue(held, ClockingValue::Of(kNow));
      sample_vars_[{std::string(block.name), std::string(sig.signal_name)}] =
          held;
    }
  }
}

static bool ReadClockvar(const ClockingBlock* block,
                         std::string_view field_name, SimContext& ctx,
                         Arena& arena, Logic4Vec& out) {
  auto* mgr = ctx.GetClockingManager();
  if (block == nullptr) return false;
  const ClockingSignal* sig = mgr->FindBlockSignal(*block, field_name);
  if (sig != nullptr && sig->variable == nullptr) {
    if (const ClockingValue* held =
            mgr->GetSampledVec(block->name, field_name)) {
      out = held->ToVec(arena);
    } else {
      out = MakeAllX(arena, PresentValue(*block, *sig, ctx).width);
    }
    return true;
  }
  auto* sig_var = mgr->ClockvarVariable(*block, field_name, ctx);
  if (!sig_var) return false;
  if (const ClockingValue* held = mgr->GetSampledVec(block->name, field_name)) {
    ClockingValue fitted = *held;
    fitted.width = sig_var->value.width;
    out = fitted.ToVec(arena);
    return true;
  }
  out = MakeLogic4VecVal(arena, sig_var->value.width, 0);
  return true;
}

bool TryClockvarMemberAccess(std::string_view base_name,
                             std::string_view field_name, SimContext& ctx,
                             Arena& arena, Logic4Vec& out) {
  auto* mgr = ctx.GetClockingManager();
  if (!mgr) return false;
  return ReadClockvar(mgr->FindInScope(base_name, ctx), field_name, ctx, arena,
                      out);
}

void ClockingManager::BindCheckerFormal(const Variable* formal,
                                        std::string block_name,
                                        std::string field) {
  checker_formals_[formal] = {std::move(block_name), std::move(field)};
}

const std::pair<std::string, std::string>* ClockingManager::CheckerFormal(
    const Variable* formal) const {
  auto it = checker_formals_.find(formal);
  return it == checker_formals_.end() ? nullptr : &it->second;
}

bool TryCheckerFormalClockvar(const Variable* formal, SimContext& ctx,
                              Arena& arena, Logic4Vec& out) {
  auto* mgr = ctx.GetClockingManager();
  const auto* bound = mgr != nullptr ? mgr->CheckerFormal(formal) : nullptr;
  if (bound == nullptr) return false;
  return ReadClockvar(mgr->Find(bound->first), bound->second, ctx, arena, out);
}

bool TryClockvarPathRead(const Expr* expr, SimContext& ctx, Arena& arena,
                         Logic4Vec& out) {
  if (expr->lhs->kind != ExprKind::kMemberAccess ||
      ctx.GetClockingManager() == nullptr) {
    return false;
  }
  const ClockingBlock* block = ResolveClockingBlockOf(expr->lhs, ctx);
  if (block == nullptr) return false;
  return ReadClockvar(block, expr->rhs->text, ctx, arena, out);
}

}  // namespace delta
