#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "elaborator/rtlir.h"
#include "elaborator/sensitivity.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/awaiters.h"
#include "simulator/contassign_delay.h"
#include "simulator/contassign_strength.h"
#include "simulator/deferred_caller.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/exec_task.h"
#include "simulator/interconnect_drive.h"
#include "simulator/lowerer.h"
#include "simulator/lowerer_always_comb.h"
#include "simulator/lowerer_contassign_driver.h"
#include "simulator/lowerer_net_array_contassign.h"
#include "simulator/module_path_delay.h"
#include "simulator/net.h"
#include "simulator/process.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"
#include "simulator/specify_sdf.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/stmt_exec.h"
#include "simulator/stmt_exec_internal.h"
#include "simulator/stmt_result.h"
#include "simulator/variable.h"

namespace delta {

static bool Logic4VecEqual(const Logic4Vec& a, const Logic4Vec& b) {
  if (a.nwords != b.nwords) return false;
  for (uint32_t i = 0; i < a.nwords; ++i) {
    if (a.words[i].aval != b.words[i].aval ||
        a.words[i].bval != b.words[i].bval)
      return false;
  }
  return true;
}

struct ContAssignDelayExprs {
  const Expr* rise = nullptr;
  const Expr* fall = nullptr;
  const Expr* decay = nullptr;
};

struct ContAssignParams {
  Expr* lhs;
  Expr* rhs;
  DriverStrength ds;
  ContAssignDelayExprs delays;
  uint32_t width = 0;
  StreamLeafSpan stream_leaf;
  const Stmt* array_assign = nullptr;
  ContAssignWhole whole;

  std::string inst_prefix;

  std::string interconnect_load;
  std::string interconnect_source;

  bool nonresistive_switch = false;

  bool resistive_switch = false;
  const Expr* data_input = nullptr;

  const Expr* three_state_ctrl = nullptr;
  const Expr* three_state_pass = nullptr;

  int64_t preset_driver = -1;

  std::string module_path_port;
  bool path_delayed_at_connection = false;
  bool rounds_reals = false;
};

static ContAssignDelays BuildContAssignDelays(const ContAssignDelayExprs& exprs,
                                              SimContext& ctx, Arena& arena) {
  ContAssignDelays d;
  d.rise = DelayExprToTicks(exprs.rise, ctx, arena);
  d.fall = exprs.fall ? DelayExprToTicks(exprs.fall, ctx, arena) : 0;
  d.decay = exprs.decay ? DelayExprToTicks(exprs.decay, ctx, arena) : 0;
  d.has_fall = exprs.fall != nullptr;
  d.has_decay = exprs.decay != nullptr;
  return d;
}

enum class GateBit : uint8_t { kZero, kOne, kUnknown, kHighz };

static GateBit LowGateBit(const Logic4Vec& v) {
  if (v.nwords == 0) return GateBit::kUnknown;
  bool aval = (v.words[0].aval & 1U) != 0;
  bool bval = (v.words[0].bval & 1U) != 0;
  if (!bval) return aval ? GateBit::kOne : GateBit::kZero;
  return aval ? GateBit::kUnknown : GateBit::kHighz;
}

static DriverStrength ThreeStateGateStrength(const ContAssignParams& params,
                                             DriverStrength drive,
                                             SimContext& ctx, Arena& arena) {
  GateBit ctrl = LowGateBit(EvalExpr(params.three_state_ctrl, ctx, arena));
  if (ctrl == GateBit::kZero || ctrl == GateBit::kOne) return drive;
  GateBit passed = LowGateBit(EvalExpr(params.three_state_pass, ctx, arena));
  DriverStrength one_sided = drive;
  if (passed == GateBit::kZero) {
    one_sided.s1 = Strength::kHighz;
    return one_sided;
  }
  if (passed == GateBit::kOne) {
    one_sided.s0 = Strength::kHighz;
    return one_sided;
  }
  return drive;
}

static Net* DataInputNet(const Expr* data, SimContext& ctx) {
  const Expr* base = data->kind == ExprKind::kSelect ? data->base : data;
  if (base->kind == ExprKind::kMemberAccess) {
    return FindHierarchicalNet(base, ctx);
  }
  return base->kind == ExprKind::kIdentifier ? ctx.FindNet(base->text)
                                             : nullptr;
}

static NetStrength DataInputStrength(const Expr* data, SimContext& ctx) {
  Net* net = DataInputNet(data, ctx);
  if (net == nullptr) {
    return {Strength::kStrong, Strength::kStrong, Strength::kStrong,
            Strength::kStrong};
  }
  if (data->kind != ExprKind::kSelect) return net->resolved_strength;
  int64_t index = SelectBoundValue(EvalExpr(data->index, ctx, ctx.GetArena()));
  PackedRange range = net->resolved->DeclaredRange();
  return net->BitStrength(static_cast<uint32_t>(range.OffsetOf(index)));
}

static Strength ReducedRangeLow(Strength (*reduce)(Strength), Strength hi,
                                Strength lo) {
  Strength low = reduce(lo);
  return low == reduce(hi) ? Strength::kHighz : low;
}

static DriverStrength ComputeEffectiveDriverStrength(
    const ContAssignParams& params, SimContext& ctx) {
  DriverStrength effective_ds = params.ds;
  if (params.nonresistive_switch || params.resistive_switch) {
    NetStrength ns = DataInputStrength(params.data_input, ctx);
    auto reduce =
        params.resistive_switch ? &ReduceResistive : &ReduceNonresistive;
    effective_ds = {reduce(ns.s0_hi), reduce(ns.s1_hi),
                    ReducedRangeLow(reduce, ns.s0_hi, ns.s0_lo),
                    ReducedRangeLow(reduce, ns.s1_hi, ns.s1_lo)};
  }
  if (params.three_state_ctrl != nullptr) {
    return ThreeStateGateStrength(params, effective_ds, ctx, ctx.GetArena());
  }
  return effective_ds;
}

static Logic4Vec StreamLeafValue(const ContAssignParams& params,
                                 SimContext& ctx, Arena& arena) {
  const StreamLeafSpan& leaf = params.stream_leaf;
  Logic4Vec stream = BitStreamSource(params.rhs, ctx, arena);
  if (leaf.bit_offset == 0) {
    StreamFitsTarget(BitStreamFitOf(params.rhs, params.rhs->range.start),
                     stream, leaf.target_width, ctx);
  }
  if (stream.width < leaf.target_width) {
    stream =
        RightPadStreamToWidth(stream, stream.width, leaf.target_width, arena);
  }
  return ExtractBitField(arena, stream,
                         stream.width - leaf.bit_offset - params.width,
                         params.width);
}

static Logic4Vec EvalContAssignRhs(const ContAssignParams& params,
                                   SimContext& ctx, Arena& arena) {
  if (params.stream_leaf.target_width != 0)
    return StreamLeafValue(params, ctx, arena);
  if (params.array_assign != nullptr) return EvalExpr(params.rhs, ctx, arena);
  Logic4Vec value = EvalExpr(params.rhs, ctx, arena, params.width);
  if (params.rounds_reals)
    value = RoundedIfReal(value, kRoundedRealWidth, arena);
  if (params.rhs->kind != ExprKind::kStreamingConcat) return value;
  return FitStreamToTarget(value,
                           {.layout = StreamTargetLayout(params.lhs, ctx),
                            .width = params.width,
                            .loc = params.rhs->range.start},
                           ctx, arena);
}

static bool ContAssignSupportsStructuredLhs(ExprKind k) {
  return k == ExprKind::kSelect || k == ExprKind::kConcatenation ||
         k == ExprKind::kAssignmentPattern || k == ExprKind::kStreamingConcat ||
         k == ExprKind::kMemberAccess;
}

static void ApplyContAssignToVariable(const ContAssignParams& params,
                                      const Logic4Vec& driven_val,
                                      SimContext& ctx, Arena& arena) {
  if (params.lhs->kind != ExprKind::kIdentifier) {
    if (params.array_assign != nullptr) {
      ExecBlockingAssignImpl(params.array_assign, ctx, arena);
    } else {
      PerformBlockingAssign(params.lhs, driven_val, ctx, arena);
    }
    return;
  }
  if (params.rhs->kind == ExprKind::kConcatenation) {
    const ArrayInfo* info = ctx.FindArrayInfo(params.lhs->text);
    if (info != nullptr && !info->is_dynamic) {
      DistributeConcatToArray(params.lhs->text, *info, params.rhs, ctx, arena);
      return;
    }
  }
  if (params.array_assign != nullptr) {
    ExecBlockingAssignImpl(params.array_assign, ctx, arena);
    return;
  }
  auto* var = ctx.FindVariable(EnclosingScopedName(*params.lhs));
  if (var == nullptr) return;
  if (!var->cont_assign_reevaluate) {
    var->cont_assign_reevaluate = [params = params, &ctx, &arena]() {
      ApplyContAssignToVariable(params, EvalContAssignRhs(params, ctx, arena),
                                ctx, arena);
    };
  }
  WriteVar(var, ConvertRealOnAssign(driven_val, *var, arena), arena);
}

static Logic4Vec ValueForNet(const Net& net, const Logic4Vec& value,
                             Arena& arena) {
  const Variable& storage = *net.resolved;
  if (!storage.is_real) return value;
  return ConvertRealForKnownLhs(value, true, storage.value.width, arena);
}

static void ApplyContAssignResult(const ContAssignParams& params,
                                  const ContAssignDriver& drv,
                                  const ContAssignDrivenValue& driven,
                                  SimContext& ctx, Arena& arena) {
  if (drv.net) {
    const Logic4Vec kValue = ValueForNet(*drv.net, driven.value, arena);
    ApplyContAssignToNet(drv, ContAssignDrivenValue{kValue, driven.strength},
                         &ctx.GetScheduler(), arena);
  } else {
    ApplyContAssignToVariable(params, driven.value, ctx, arena);
  }
}

static Logic4Vec CurrentContAssignOldValue(const ContAssignParams& params,
                                           const ContAssignDriver& drv,
                                           SimContext& ctx, Arena& arena) {
  if (drv.net != nullptr && !drv.first) {
    const Logic4Vec& own = drv.net->drivers[drv.driver_idx];
    return drv.partial ? ExtractBitField(arena, own, drv.lo, drv.width) : own;
  }
  if (drv.net == nullptr && params.lhs->kind != ExprKind::kIdentifier &&
      params.array_assign == nullptr) {
    return EvalExpr(params.lhs, ctx, arena);
  }
  Logic4Vec old_val = MakeLogic4VecVal(arena, 1, 0);
  auto* var = params.lhs->kind == ExprKind::kIdentifier
                  ? ctx.FindVariable(EnclosingScopedName(*params.lhs))
                  : nullptr;
  if (var) {
    old_val = var->value;
  } else if (drv.net && drv.net->resolved) {
    old_val = drv.partial ? ExtractBitField(arena, drv.net->resolved->value,
                                            drv.lo, drv.width)
                          : drv.net->resolved->value;
  }
  return old_val;
}

static Logic4Vec ContAssignDrivenBits(const ContAssignDriver& drv,
                                      const Logic4Vec& val, Arena& arena) {
  if (!drv.partial || drv.width == 0) return val;
  return ExtractBitField(arena,
                         ResizeToWidth(val, drv.src_lo + drv.width, arena),
                         drv.src_lo, drv.width);
}

static uint32_t ContAssignTransitionWidth(const ContAssignDriver& drv,
                                          uint32_t declared_width) {
  return drv.partial ? drv.width : declared_width;
}

struct InertialReeval {
  bool collapsed = false;
  bool rescheduled = false;
  SimTime target;
};

struct PendingContAssignTransition {
  const Logic4Vec& old_val;
  Logic4Vec& val;
};

struct InertialLoopCtx {
  const ContAssignParams& params;
  const ContAssignDelays& d;
  const ContAssignDriver& drv;
  SimContext& ctx;
  Arena& arena;
};

static InertialReeval ReevalInertialContAssign(
    const InertialLoopCtx& loop, const PendingContAssignTransition& xition) {
  InertialReeval result;
  auto new_val = EvalContAssignRhs(loop.params, loop.ctx, loop.arena);
  if (Logic4VecEqual(new_val, xition.val)) return result;
  xition.val = new_val;
  auto driven = ContAssignDrivenBits(loop.drv, new_val, loop.arena);
  if (Logic4VecEqual(driven, xition.old_val)) {
    result.collapsed = true;
    return result;
  }
  uint64_t ticks = SelectTransitionDelay(
      loop.params.whole,
      {xition.old_val, driven,
       ContAssignTransitionWidth(loop.drv, loop.params.width)},
      loop.d, loop.ctx, loop.arena);
  result.rescheduled = true;
  result.target = loop.ctx.CurrentTime() + SimTime{ticks};
  return result;
}

static void CommitContAssignValue(const ContAssignParams& params,
                                  const ContAssignDriver& drv,
                                  const Logic4Vec& val, SimContext& ctx,
                                  Arena& arena) {
  DriverStrength effective_ds = ComputeEffectiveDriverStrength(params, ctx);
  auto driven_val = ApplyHighzStrengthsToValue(val, effective_ds, arena);
  ApplyContAssignResult(
      params, drv, ContAssignDrivenValue{driven_val, effective_ds}, ctx, arena);
}

static Net* NetNamedBy(const Expr* e, SimContext& ctx) {
  if (e->kind == ExprKind::kIdentifier) {
    return ctx.FindNet(EnclosingScopedName(*e));
  }
  if (e->kind != ExprKind::kMemberAccess) return nullptr;
  return FindHierarchicalNet(e, ctx);
}

static Net* NetArrayElementNamedBy(const Expr* e, SimContext& ctx) {
  std::vector<const Expr*> indices;
  const Expr* root = e;
  while (root->kind == ExprKind::kSelect && root->index_end == nullptr) {
    indices.push_back(root->index);
    root = root->base;
  }
  if (indices.empty() || root->kind != ExprKind::kIdentifier) return nullptr;
  std::string_view name = root->text;
  if (ctx.FindArrayInfo(name) == nullptr || ctx.FindNet(name) == nullptr) {
    return nullptr;
  }
  std::string key(name);
  for (auto it = indices.rbegin(); it != indices.rend(); ++it) {
    Logic4Vec idx = EvalExpr(*it, ctx, ctx.GetArena());
    if (!idx.IsKnown()) return nullptr;
    key += "[" + std::to_string(idx.ToUint64()) + "]";
  }
  return ctx.FindNet(key);
}

static ContAssignDriver MakeContAssignDriver(const Expr* lhs, SimContext& ctx) {
  ContAssignDriver drv;
  if (lhs->kind == ExprKind::kIdentifier ||
      lhs->kind == ExprKind::kMemberAccess) {
    drv.net = NetNamedBy(lhs, ctx);
  } else if (Net* elem = NetArrayElementNamedBy(lhs, ctx)) {
    drv.net = elem;
  } else if (lhs->kind == ExprKind::kSelect && lhs->base != nullptr) {
    Net* net = NetNamedBy(lhs->base, ctx);
    if (net == nullptr) net = NetArrayElementNamedBy(lhs->base, ctx);
    if (net != nullptr && net->resolved != nullptr) {
      drv.net = net;
      drv.partial = true;
    }
  }
  drv.driver_idx = drv.net ? drv.net->drivers.size() : 0;
  drv.first = true;
  if (const Process* proc = ctx.CurrentProcess())
    drv.origin = proc->inst_prefix;
  return drv;
}

static void RefreshContAssignDriverBits(ContAssignDriver& drv, const Expr* lhs,
                                        SimContext& ctx, Arena& arena) {
  if (!drv.partial) return;
  PartSelectBits bits = SelectStorageBits(*drv.net->resolved, lhs, ctx, arena);
  drv.lo = bits.lo;
  drv.width = bits.width;
  drv.src_lo = bits.src_lo;
}

static uint64_t RemainingTicks(SimTime target, SimContext& ctx) {
  return (target.ticks > ctx.CurrentTime().ticks)
             ? (target.ticks - ctx.CurrentTime().ticks)
             : 0;
}

static bool ApplyInertialReeval(const InertialLoopCtx& loop,
                                const PendingContAssignTransition& xition,
                                SimTime& target) {
  InertialReeval re = ReevalInertialContAssign(loop, xition);
  if (re.collapsed) return true;
  if (re.rescheduled) target = re.target;
  return false;
}

static ExecTask RunInertialContAssignDelay(
    const InertialLoopCtx& loop, const std::vector<std::string_view>& read_vars,
    const Logic4Vec& old_val, Logic4Vec& val, uint64_t ticks) {
  SimTime target = loop.ctx.CurrentTime() + SimTime{ticks};
  for (uint64_t remaining = RemainingTicks(target, loop.ctx); remaining > 0;
       remaining = RemainingTicks(target, loop.ctx)) {
    if (co_await InertialDelayAwaiter{loop.ctx, remaining, read_vars}) break;
    if (ApplyInertialReeval(loop, PendingContAssignTransition{old_val, val},
                            target))
      break;
  }
  co_return StmtResult::kDone;
}

static std::string_view ContAssignTargetName(const Expr* lhs) {
  if (lhs->kind == ExprKind::kIdentifier) return lhs->text;
  if (lhs->kind == ExprKind::kSelect &&
      lhs->base->kind == ExprKind::kIdentifier) {
    return lhs->base->text;
  }
  return {};
}

static const SpecifyManager* ModulePathManagerFor(SimContext& ctx,
                                                  std::string_view target) {
  if (target.empty()) return nullptr;
  const SpecifyManager& mgr = ctx.AcquireSpecifyManager();
  return IsModulePathOutput(mgr, target) ? &mgr : nullptr;
}

struct ContAssignWait {
  const ContAssignParams& params;
  SimContext& ctx;
  Arena& arena;
  const std::vector<std::string_view>& read_vars;
  const SpecifyManager* path_mgr;
  std::string_view path_output;
  const std::function<void(const Logic4Vec&)>& commit;
  std::vector<ModulePathMove>& path_moves;
};

struct ContAssignTiming {
  ContAssignDelays d;
  bool delayed = false;
};

static bool AnnotatedGateDelays(const ContAssignParams& params, SimContext& ctx,
                                ContAssignDelays& d) {
  const PrimitiveDriver* driver =
      ctx.AcquireSpecifyManager().FindAnnotatedPrimitiveDriver(
          params.inst_prefix, ContAssignTargetName(params.lhs));
  if (driver == nullptr) return false;
  d.rise = driver->delays[0];
  d.fall = driver->delays[1];
  d.decay = driver->delays[2];
  d.has_fall = true;
  d.has_decay = true;
  return true;
}

static uint64_t DistributedTicks(const ContAssignWait& w,
                                 const ContAssignDriver& drv,
                                 const ContAssignTiming& timing,
                                 const Logic4Vec& val) {
  if (!timing.delayed) return 0;
  return SelectTransitionDelay(
      w.params.whole,
      {CurrentContAssignOldValue(w.params, drv, w.ctx, w.arena),
       ContAssignDrivenBits(drv, val, w.arena),
       ContAssignTransitionWidth(drv, w.params.width)},
      timing.d, w.ctx, w.arena);
}

static ModulePathBits PathBitsOfElement(const ContAssignWait& w,
                                        const ArrayInfo& info) {
  const PackedLevel kElements = ModulePathArrayElements(info);
  const int64_t kIndex =
      SelectBoundValue(EvalExpr(w.params.lhs->index, w.ctx, w.arena));
  return ModulePathBits{
      .value_low = 0,
      .output_low = kElements.range.OffsetOf(kIndex) * kElements.elem_width,
      .output_high = std::numeric_limits<int64_t>::max()};
}

static std::optional<ModulePathBits> PathBitsDriven(
    const ContAssignWait& w, const ContAssignDriver& drv) {
  if (w.params.array_assign != nullptr) return std::nullopt;
  if (!w.params.module_path_port.empty()) {
    return ModulePathBits{.value_low = drv.src_lo,
                          .output_low = drv.src_lo,
                          .output_high = int64_t{w.params.width} - 1};
  }
  if (const ArrayInfo* info = w.ctx.FindArrayInfo(w.path_output))
    return PathBitsOfElement(w, *info);
  constexpr int64_t kNoHighest = std::numeric_limits<int64_t>::max();
  if (drv.net != nullptr || w.params.lhs->kind == ExprKind::kIdentifier) {
    return ModulePathBits{.value_low = drv.src_lo,
                          .output_low = drv.lo,
                          .output_high = kNoHighest};
  }
  const PartSelectBits kBits = SelectStorageBits(
      *w.ctx.FindVariable(w.path_output), w.params.lhs, w.ctx, w.arena);
  return ModulePathBits{.value_low = 0,
                        .output_low = int64_t{kBits.lo} - kBits.src_lo,
                        .output_high = kNoHighest};
}

static ExecTask RunPathDelayedDrive(const ContAssignWait& w,
                                    const ContAssignDriver& drv,
                                    const ContAssignTiming& timing,
                                    const Logic4Vec& val) {
  const bool kAtPort = !w.params.module_path_port.empty();
  std::vector<std::string> path_sources;
  std::vector<std::string_view> wake = w.read_vars;
  if (kAtPort) {
    path_sources = ModulePathSourcesOf(*w.path_mgr, w.path_output);
    wake.insert(wake.end(), path_sources.begin(), path_sources.end());
  }
  const Logic4Vec kHeld =
      CurrentContAssignOldValue(w.params, drv, w.ctx, w.arena);
  const auto kTargetOf = [&](const Logic4Vec& value) {
    const Logic4Vec kFitted =
        kHeld.is_real ? value
                      : RoundedIfReal(value, kRoundedRealWidth, w.arena);
    return ModulePathTarget{
        .value = kFitted,
        .distributed_ticks = DistributedTicks(w, drv, timing, kFitted)};
  };
  const ModulePathDrive kDrive{
      .ctx = w.ctx,
      .arena = w.arena,
      .mgr = *w.path_mgr,
      .output = w.path_output,
      .sources = wake,
      .at_port = kAtPort,
      .bits = PathBitsDriven(w, drv),
      .moves = w.path_moves,
      .evaluate =
          [&]() {
            return kTargetOf(EvalContAssignRhs(w.params, w.ctx, w.arena));
          },
      .commit = w.commit};
  co_await RunModulePathTransition(kDrive, kHeld, kTargetOf(val));
  co_return StmtResult::kDone;
}

static ExecTask RunContAssignWait(const ContAssignWait& w,
                                  const ContAssignDriver& drv, Logic4Vec& val,
                                  bool* committed) {
  ContAssignTiming timing;
  timing.delayed = w.params.delays.rise != nullptr;
  if (timing.delayed)
    timing.d = BuildContAssignDelays(w.params.delays, w.ctx, w.arena);
  if (AnnotatedGateDelays(w.params, w.ctx, timing.d)) timing.delayed = true;
  const Logic4Vec kOldVal =
      CurrentContAssignOldValue(w.params, drv, w.ctx, w.arena);
  const uint64_t kTicks = DistributedTicks(w, drv, timing, val);

  const bool kFirstAtPort = !w.params.module_path_port.empty() && drv.first;
  if (kFirstAtPort && w.path_mgr != nullptr &&
      !ModulePathSourcesOf(*w.path_mgr, w.path_output).empty()) {
    val = MakeAllX(w.arena, val.width);
  }
  if (w.path_mgr != nullptr && !kFirstAtPort &&
      !Logic4VecEqual(ContAssignDrivenBits(drv, val, w.arena), kOldVal)) {
    co_await RunPathDelayedDrive(w, drv, timing, val);
    *committed = true;
    co_return StmtResult::kDone;
  }

  if (kTicks > 0 && !w.read_vars.empty()) {
    InertialLoopCtx loop{w.params, timing.d, drv, w.ctx, w.arena};
    co_await RunInertialContAssignDelay(loop, w.read_vars, kOldVal, val,
                                        kTicks);
  } else if (kTicks > 0) {
    co_await DelayAwaiter{w.ctx, kTicks};
  }
  co_return StmtResult::kDone;
}

struct InterconnectDelayQuery {
  const ContAssignParams& params;
  const ContAssignDriver& drv;
  const Logic4Vec& val;
  SimContext& ctx;
  Arena& arena;
};

static void CommitAcrossInterconnect(
    const InterconnectDelayQuery& q,
    const std::shared_ptr<InterconnectSchedule>& schedule,
    const std::function<void(const Logic4Vec&)>& commit) {
  const SpecifyManager& mgr = q.ctx.AcquireSpecifyManager();
  if (schedule->shadow != nullptr &&
      mgr.HasSourceSpecificInterconnectDelay(q.params.interconnect_load)) {
    return;
  }
  const std::optional<InterconnectDelay> kAnnotated =
      q.params.interconnect_load.empty()
          ? std::nullopt
          : mgr.ConnectionInterconnectDelay(q.params.interconnect_source,
                                            q.params.interconnect_load);
  if (!kAnnotated.has_value()) {
    commit(q.val);
    return;
  }
  const Logic4Vec kHeld =
      CurrentContAssignOldValue(q.params, q.drv, q.ctx, q.arena);
  const Logic4Vec kBits = ContAssignDrivenBits(q.drv, q.val, q.arena);
  DriveAcrossInterconnect(schedule, *kAnnotated,
                          InterconnectChange{kHeld, q.val, kBits}, q.ctx,
                          commit);
}

static void FollowConnectedNet(
    const ContAssignParams& params, InterconnectSchedule& schedule,
    SimContext& ctx, const std::function<void(const Logic4Vec&)>& commit) {
  if (params.interconnect_source.empty()) return;
  std::string dotted = params.interconnect_source;
  std::ranges::replace(dotted, '/', '.');
  Net* net = ctx.FindNet(dotted);
  if (net == nullptr) return;
  schedule.shadow = std::make_shared<InterconnectShadow>();
  FollowNetDrivers(
      *net, schedule.shadow,
      InterconnectEnds{params.interconnect_source, params.interconnect_load},
      ctx, commit);
}

static std::string ModulePathOutputName(const ContAssignParams& params) {
  if (!params.module_path_port.empty()) return params.module_path_port;
  if (params.path_delayed_at_connection) return {};
  std::string_view target_name = ContAssignTargetName(params.lhs);
  if (target_name.empty()) return {};
  return params.inst_prefix + std::string(target_name);
}

static bool WatchDataInputStrength(const ContAssignParams& params,
                                   SimContext& ctx) {
  if (!params.nonresistive_switch && !params.resistive_switch) return false;
  Net* net = DataInputNet(params.data_input, ctx);
  if (net != nullptr) net->strength_watched = true;
  return true;
}

static bool TakesWholeArray(const ContAssignParams& params, SimContext& ctx) {
  if (params.lhs->kind == ExprKind::kIdentifier) {
    return ctx.FindArrayInfo(params.lhs->text) != nullptr ||
           NamesVariableSizeArray(params.lhs->text, ctx);
  }
  size_t depth = 0;
  if (MemberArrayOperand(params.lhs, ctx, depth) != nullptr) return true;
  return params.lhs->kind == ExprKind::kSelect &&
         params.rhs->kind == ExprKind::kIdentifier &&
         NamesVariableSizeArray(params.rhs->text, ctx);
}

static const Stmt* UnpackedArrayAssign(const ContAssignParams& params,
                                       SimContext& ctx, Arena& arena) {
  if (!TakesWholeArray(params, ctx)) return nullptr;
  auto* stmt = arena.Create<Stmt>();
  stmt->kind = StmtKind::kBlockingAssign;
  stmt->lhs = params.lhs;
  stmt->rhs = params.rhs;
  stmt->range = {.start = params.lhs->range.start,
                 .end = params.rhs->range.end};
  return stmt;
}

static HandleNames HandlesReadForTheirMethods(const Expr* rhs,
                                              SimContext& ctx) {
  std::unordered_set<std::string> names;
  std::unordered_set<std::string> objects;
  CollectExprReadsAndMethodObjects(rhs, names, objects);
  HandleNames handles;
  for (const std::string& object : objects) {
    if (!names.contains(object) && !ctx.GetVariableClassType(object).empty()) {
      handles.insert(object);
    }
  }
  return handles;
}

static SimCoroutine MakeContAssignCoroutine(ContAssignParams params,
                                            SimContext& ctx, Arena& arena) {
  if (!params.lhs) co_return;
  bool lhs_is_name = params.lhs->kind == ExprKind::kIdentifier;
  if (!lhs_is_name && !ContAssignSupportsStructuredLhs(params.lhs->kind)) {
    co_return;
  }

  params.array_assign = UnpackedArrayAssign(params, ctx, arena);
  std::unordered_set<std::string> read_strs;
  CollectExprAndStaticReads(params.rhs, ctx, read_strs);
  std::vector<std::string_view> read_vars = WatchedNames(read_strs, ctx);
  const HandleNames kHandles = HandlesReadForTheirMethods(params.rhs, ctx);
  bool passes_strength = WatchDataInputStrength(params, ctx);

  ContAssignDriver drv = MakeContAssignDriver(params.lhs, ctx);
  params.rounds_reals = drv.net != nullptr && !drv.net->resolved->is_real;
  if (params.preset_driver >= 0) {
    drv.driver_idx = static_cast<size_t>(params.preset_driver);
    drv.first = false;
  }

  std::string path_output = ModulePathOutputName(params);

  std::function<void(const Logic4Vec&)> commit = [&](const Logic4Vec& v) {
    CommitContAssignValue(params, drv, v, ctx, arena);
    drv.first = false;
  };
  InterconnectScheduleOwner interconnect;
  FollowConnectedNet(params, *interconnect.schedule, ctx, commit);
  drv.source_port = params.module_path_port;

  const SpecifyManager* path_mgr = ModulePathManagerFor(ctx, path_output);

  std::vector<ModulePathMove> path_moves;
  bool evaluated_once = false;
  while (!evaluated_once || !ctx.StopRequested()) {
    evaluated_once = true;
    auto val = EvalContAssignRhs(params, ctx, arena);
    RefreshContAssignDriverBits(drv, params.lhs, ctx, arena);

    bool committed = false;
    if (ContAssignDelays filed; params.delays.rise || path_mgr != nullptr ||
                                AnnotatedGateDelays(params, ctx, filed)) {
      ContAssignWait wait{params,   ctx,         arena,  read_vars,
                          path_mgr, path_output, commit, path_moves};
      co_await RunContAssignWait(wait, drv, val, &committed);
    }

    if (!committed) {
      InterconnectDelayQuery query{params, drv, val, ctx, arena};
      CommitAcrossInterconnect(query, interconnect.schedule, commit);
    }

    if (read_vars.empty()) {
      co_await AwaitInterconnectArrivals(*interconnect.schedule, ctx);
      break;
    }
    co_await AnyChangeAwaiter{.ctx = ctx,
                              .var_names = read_vars,
                              .finished = nullptr,
                              .strength_changes = passes_strength,
                              .handles = &kHandles,
                              .part_gates = nullptr};
  }
}
static int64_t PresetDelayedDriver(const ContAssignParams& p,
                                   const Process& owner, SimContext& ctx,
                                   Arena& arena) {
  if (p.delays.rise == nullptr) return -1;
  Process stand_in;
  stand_in.stand_in = true;
  stand_in.inst_prefix = owner.inst_prefix;
  stand_in.gen_prefixes = owner.gen_prefixes;
  stand_in.saved_scope_stack = owner.saved_scope_stack;
  CallerStandIn in_owner(&stand_in, ctx);
  ContAssignDriver drv = MakeContAssignDriver(p.lhs, ctx);
  if (drv.net == nullptr) return -1;
  RefreshContAssignDriverBits(drv, p.lhs, ctx, arena);
  auto slot = static_cast<int64_t>(drv.net->drivers.size());
  drv.net->drivers.push_back(ContAssignDriverValue(
      drv, MakeAllX(arena, drv.net->resolved->value.width), arena));
  drv.net->driver_strengths.push_back(p.ds);
  drv.net->Resolve(arena, nullptr);
  return slot;
}

bool Lowerer::SplitWholeNetArrayAssign(const RtlirContAssign& ca,
                                       std::vector<RtlirContAssign>& pieces) {
  if (ca.source_item == nullptr) return false;
  Process stand_in;
  stand_in.stand_in = true;
  stand_in.inst_prefix = inst_prefix_;
  stand_in.gen_prefixes.assign(ca.gen_block_prefixes.begin(),
                               ca.gen_block_prefixes.end());
  InstallGenBlockConsts(ca.gen_block_consts, &stand_in);
  CallerStandIn in_scope(&stand_in, ctx_);
  return SplitNetArrayContAssign(ca, ctx_, arena_, pieces);
}

void Lowerer::LowerContAssign(const RtlirContAssign& ca, bool from_program) {
  std::vector<RtlirContAssign> pieces;
  if (SplitWholeNetArrayAssign(ca, pieces)) {
    for (const RtlirContAssign& piece : pieces)
      LowerContAssign(piece, from_program);
    return;
  }
  auto* p = arena_.Create<Process>();
  p->kind = ProcessKind::kContAssign;
  p->id = next_id_++;

  p->home_region = from_program
                       ? Scheduler::HomeRegionForReactiveBlockingAssign()
                       : Region::kActive;
  p->is_reactive = from_program;

  p->inst_prefix = inst_prefix_;
  p->gen_prefixes.assign(ca.gen_block_prefixes.begin(),
                         ca.gen_block_prefixes.end());
  InstallGenBlockConsts(ca.gen_block_consts, p);
  ContAssignParams cap;
  cap.lhs = ca.lhs;
  cap.rhs = ca.rhs;
  cap.ds = {StrengthFromParserCode(ca.drive_strength0),
            StrengthFromParserCode(ca.drive_strength1)};
  cap.nonresistive_switch = ca.from_nonresistive_switch;
  cap.resistive_switch = ca.from_resistive_switch;
  cap.data_input = ca.data_input;
  cap.three_state_ctrl = ca.three_state_ctrl;
  cap.three_state_pass = ca.three_state_pass;
  cap.delays = {ca.delay, ca.delay_fall, ca.delay_decay};
  cap.width = ca.width;
  cap.stream_leaf = ca.stream_leaf;
  cap.whole = WholeOfConcatElement(ca);
  cap.inst_prefix = inst_prefix_;
  cap.interconnect_load = ca.interconnect_load;
  cap.interconnect_source = ca.interconnect_source;
  cap.preset_driver = PresetDelayedDriver(cap, *p, ctx_, arena_);
  cap.module_path_port = ca.module_path_port;
  cap.path_delayed_at_connection = path_delayed_ports_.contains(
      inst_prefix_ + std::string(ContAssignTargetName(ca.lhs)));
  p->coro = MakeContAssignCoroutine(cap, ctx_, arena_).Release();

  ScheduleProcess(p, ctx_);
}
}  // namespace delta
