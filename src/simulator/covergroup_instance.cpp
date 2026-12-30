#include "simulator/covergroup_instance.h"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <format>
#include <limits>
#include <map>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/coverage.h"
#include "simulator/coverage_types.h"
#include "simulator/covergroup_instance_internal.h"
#include "simulator/covergroup_item_class.h"
#include "simulator/declared_class_key.h"
#include "simulator/deferred_caller.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/gen_block_const_frame.h"
#include "simulator/process.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/stmt_exec.h"
#include "simulator/stmt_result.h"
#include "simulator/variable.h"

namespace delta {

static void RecordFormalClasses(const CovergroupInstance& inst, SimContext& ctx,
                                Arena& arena) {
  for (const FunctionArg& formal : inst.decl->formals) {
    std::string_view cls = DeclaredClassKey(formal.data_type, ctx, arena);
    if (!cls.empty()) ctx.RecordLocalClassType(formal.name, cls);
  }
}

CovergroupFrame::CovergroupFrame(const CovergroupInstance& inst,
                                 SimContext& ctx, Arena& arena,
                                 const std::vector<CovergroupCall>& calls)
    : ctx_(ctx) {
  ctx.PushScope();
  for (const CovergroupCall& c : calls) {
    if (c.function != nullptr) BindFunctionArgs(c.function, c.call, ctx, arena);
  }
  ctx.EnterSubroutineScope(ctx.Covergroups().PackageOf(inst));
  BindGenBlockConstVars(inst.scope.consts, ctx, arena);
  for (const auto& [kName, kVar] : inst.formals)
    ctx.BindLocalVariable(kName, kVar);
  ctx.PushThis(ctx.GetClassObject(inst.owner_handle));
  ctx.PushMethodClass(inst.declaring_class);
  RecordFormalClasses(inst, ctx, arena);
}

CovergroupFrame::~CovergroupFrame() {
  ctx_.PopMethodClass();
  ctx_.PopThis();
  ctx_.PopScope();
}

int64_t CovergroupIntOf(const Logic4Vec& v) {
  if (v.is_real) return static_cast<int64_t>(std::llround(RealVecToDouble(v)));
  return SelectBoundValue(v);
}

double CovergroupRealOf(const Logic4Vec& v) {
  if (v.is_real) return RealVecToDouble(v);
  return static_cast<double>(SelectBoundValue(v));
}

int64_t CovergroupInt(const Expr* e, SimContext& ctx, Arena& arena) {
  return CovergroupIntOf(EvalExpr(e, ctx, arena));
}

double CovergroupReal(const Expr* e, SimContext& ctx, Arena& arena) {
  return CovergroupRealOf(EvalExpr(e, ctx, arena));
}

CoverValueRange PointTypeBounds(const SampledCoverpoint& point) {
  if (point.width == 0 || point.width >= 64) {
    return {point.is_signed ? std::numeric_limits<int64_t>::min() : 0,
            std::numeric_limits<int64_t>::max()};
  }
  if (point.is_signed) {
    auto half = static_cast<int64_t>(uint64_t{1} << (point.width - 1));
    return {-half, half - 1};
  }
  return {0, static_cast<int64_t>((uint64_t{1} << point.width) - 1)};
}

int64_t ConvertToPointType(const Logic4Vec& v, const SampledCoverpoint& point) {
  return ConvertToPointType(
      v.is_real ? static_cast<uint64_t>(std::llround(RealVecToDouble(v)))
                : v.ToUint64(),
      point);
}

int64_t ConvertToPointType(uint64_t bits, const SampledCoverpoint& point) {
  if (point.width == 0 || point.width >= 64) return static_cast<int64_t>(bits);
  uint64_t mask = (uint64_t{1} << point.width) - 1;
  bits &= mask;
  if (point.is_signed && (bits >> (point.width - 1)) != 0) bits |= ~mask;
  return static_cast<int64_t>(bits);
}

namespace {

const ModuleItem* FormalsFunction(std::string_view name,
                                  const std::vector<FunctionArg>& formals,
                                  Arena& arena) {
  if (formals.empty()) return nullptr;
  auto* function = arena.Create<ModuleItem>();
  function->kind = ModuleItemKind::kFunctionDecl;
  function->name = name;
  function->func_args = formals;
  function->is_automatic = true;
  return function;
}

const Expr* EmptyCall(Arena& arena) {
  auto* call = arena.Create<Expr>();
  call->kind = ExprKind::kCall;
  return call;
}

const ClassTypeInfo::PropertyInfo* UnheldProperty(const Expr* e,
                                                  SimContext& ctx) {
  const ClassObject* self = ctx.CurrentThis();
  if (e->kind != ExprKind::kIdentifier || self == nullptr ||
      ctx.FindLocalVariable(e->text) != nullptr ||
      self->properties.contains(std::string(e->text))) {
    return nullptr;
  }
  const ClassTypeInfo::PropertyInfo* prop =
      self->LevelRunning(ctx.CurrentMethodClass())->FindProperty(e->text);
  return prop != nullptr && prop->width_is_declared ? prop : nullptr;
}

void SetPointType(SampledCoverpoint& point, const CoverPointDecl& decl,
                  SimContext& ctx, Arena& arena) {
  if (decl.has_data_type) {
    point.width = DeclaredTypeWidth(decl.data_type, ctx);
    point.is_signed = DeclaredTypeIsSigned(decl.data_type, ctx);
    point.is_real = DeclaredTypeIsReal(decl.data_type, ctx);
    point.is_four_state = DeclaredTypeIs4State(decl.data_type, ctx);
    point.enum_type = EnumTypeOfDataType(decl.data_type, ctx);
    if (!point.is_real) point.assigned_width = point.width;
    return;
  }
  Logic4Vec v = EvalExpr(decl.expr, ctx, arena);
  point.width = v.width;
  point.is_signed = v.is_signed;
  point.is_real = v.is_real;
  point.enum_type = EnumTypeOfExpr(decl.expr, ctx, arena);
  if (const ClassTypeInfo::PropertyInfo* prop =
          UnheldProperty(decl.expr, ctx)) {
    point.width = prop->width;
    point.is_signed = prop->is_signed;
  }
}

bool SampleHasUnknownBits(const Logic4Vec& v, const SampledCoverpoint& point) {
  if (v.is_real || !point.is_four_state) return false;
  uint32_t width = point.width == 0 ? v.width : std::min(point.width, v.width);
  for (uint32_t i = 0; i < v.nwords && i * 64 < width; ++i) {
    uint32_t bits = std::min<uint32_t>(64, width - (i * 64));
    uint64_t mask = bits == 64 ? ~uint64_t{0} : (uint64_t{1} << bits) - 1;
    if ((v.words[i].bval & mask) != 0) return true;
  }
  return false;
}

void KeepFormals(CovergroupInstance& inst, SimContext& ctx) {
  for (const FunctionArg& formal : inst.decl->formals) {
    Variable* var = ctx.FindLocalVariable(formal.name);
    if (var != nullptr) inst.formals.emplace_back(formal.name, var);
  }
}

void BuildItem(CovergroupInstance& inst, size_t index, SimContext& ctx,
               Arena& arena) {
  const CoverageSpecOrOption& item = inst.decl->items[index];
  InItemClass in_class(ClassDeclaringItem(inst, item), ctx);
  switch (item.kind) {
    case CoverageSpecKind::kCoverPoint:
      BuildCoverpoint(inst, *item.cover_point, index, ctx, arena);
      break;
    case CoverageSpecKind::kCoverCross:
      BuildCross(inst, *item.cover_cross, index, ctx, arena);
      break;
    default:
      ApplyGroupOption(inst, item.option, ctx, arena);
  }
}

void BuildItems(CovergroupInstance& inst, SimContext& ctx, Arena& arena) {
  for (const CoverageSpecKind kKind :
       {CoverageSpecKind::kOption, CoverageSpecKind::kCoverPoint,
        CoverageSpecKind::kCoverCross}) {
    for (size_t i = 0; i < inst.decl->items.size(); ++i) {
      if (inst.decl->items[i].kind == kKind) BuildItem(inst, i, ctx, arena);
    }
  }
}

void SetGuard(const Expr* iff, bool& has_guard, bool& guard_value,
              SimContext& ctx, Arena& arena) {
  has_guard = iff != nullptr;
  guard_value = !has_guard || EvalExpr(iff, ctx, arena).IsTruthy();
}

void SetGuards(CovergroupInstance& inst, SimContext& ctx, Arena& arena) {
  for (SampledCoverpoint& point : inst.points) {
    InItemClass in_class(point.declaring_class, ctx);
    CoverPoint* cp = point.point;
    SetGuard(point.iff, cp->has_iff_guard, cp->iff_guard_value, ctx, arena);
    for (const auto& [kIndex, kGuard] : point.bin_guards) {
      CoverBin& bin = cp->bins[kIndex];
      SetGuard(kGuard, bin.has_iff_guard, bin.iff_guard_value, ctx, arena);
    }
  }
  for (SampledCross& sampled : inst.crosses) {
    InItemClass in_class(sampled.declaring_class, ctx);
    CrossCover& cross = inst.group->crosses[sampled.index];
    SetGuard(sampled.iff, cross.has_iff_guard, cross.iff_guard_value, ctx,
             arena);
    for (const auto& [kIndex, kGuard] : sampled.bin_guards) {
      CrossBin& bin = cross.bins[kIndex];
      SetGuard(kGuard, bin.has_iff_guard, bin.iff_guard_value, ctx, arena);
    }
  }
}

struct SampledValues {
  std::vector<std::pair<std::string, int64_t>> integral;
  std::vector<std::pair<std::string, double>> real;

  std::string Of(const std::string& name) const {
    auto held =
        std::ranges::find(real, name, &std::pair<std::string, double>::first);
    if (held != real.end()) return std::format("{}", held->second);
    auto found = std::ranges::find(integral, name,
                                   &std::pair<std::string, int64_t>::first);
    return std::to_string(found->second);
  }
};

SampledValues ReadPoints(const CovergroupInstance& inst, SimContext& ctx,
                         Arena& arena) {
  SampledValues values;
  for (const SampledCoverpoint& point : inst.points) {
    InItemClass in_class(point.declaring_class, ctx);
    Logic4Vec v = EvalExpr(point.expr, ctx, arena, point.assigned_width);
    const std::string& name = point.point->name;
    if (point.is_real) {
      values.real.emplace_back(
          name, v.is_real ? RealVecToDouble(v)
                          : static_cast<double>(ConvertToPointType(v, point)));
    } else {
      point.point->sample_has_xz = SampleHasUnknownBits(v, point);
      values.integral.emplace_back(name, ConvertToPointType(v, point));
    }
  }
  return values;
}

void ReportIllegalCrossProducts(const CovergroupInstance& inst, SourceLoc loc,
                                SimContext& ctx) {
  for (const SampledCross& sampled : inst.crosses) {
    const CrossCover& cross = inst.group->crosses[sampled.index];
    if (cross.has_iff_guard && !cross.iff_guard_value) continue;
    for (const IllegalCrossProducts& sel : sampled.illegal) {
      bool hit = std::ranges::any_of(sel.tuples, [&](const auto& tuple) {
        return CoverageDB::CrossTupleSampled(inst.group, &cross, tuple);
      });
      if (hit) {
        ctx.GetDiag().Error(
            loc,
            std::format("sampled values of cross '{}' fall in its illegal "
                        "bins '{}'",
                        cross.name, sel.bins_name),
            Subclause("19.6.3"));
      }
    }
  }
}

class InCovergroupScope {
 public:
  InCovergroupScope(const CovergroupInstance& inst, SimContext& ctx)
      : ctx_(ctx),
        building_(
            ctx.CurrentProcess() == nullptr
                ? ctx.ExchangeLoweringGenPrefixes(&inst.scope.gen_prefixes)
                : nullptr) {
    EnterCalleeInstance(ctx, {nullptr, inst.scope.inst_prefix, &inst.scope});
  }
  InCovergroupScope(const InCovergroupScope&) = delete;
  InCovergroupScope& operator=(const InCovergroupScope&) = delete;
  ~InCovergroupScope() {
    LeaveCalleeInstance(ctx_);
    if (ctx_.CurrentProcess() == nullptr)
      ctx_.ExchangeLoweringGenPrefixes(building_);
  }

 private:
  SimContext& ctx_;
  const std::vector<std::string>* building_;
};

void SampleInstance(CovergroupInstance& inst, const Expr* call, SimContext& ctx,
                    Arena& arena) {
  if (!inst.group->collecting) return;
  CovergroupFrame frame(inst, ctx, arena, {{inst.sample_function, call}});
  SampledValues values;
  {
    InCovergroupScope in_scope(inst, ctx);
    SetGuards(inst, ctx, arena);
    values = ReadPoints(inst, ctx, arena);
  }
  std::vector<uint64_t> violations;
  violations.reserve(inst.group->coverpoints.size());
  for (const CoverPoint& cp : inst.group->coverpoints) {
    violations.push_back(cp.illegal_violations);
  }
  ctx.CoverageData().Sample(inst.group, values.integral, values.real);
  size_t index = 0;
  for (const CoverPoint& cp : inst.group->coverpoints) {
    if (cp.illegal_violations > violations[index++]) {
      ctx.GetDiag().Error(
          call->range.start,
          std::format("sampled value {} of coverpoint '{}' falls in an "
                      "illegal bin",
                      values.Of(cp.name), cp.name),
          Subclause("19.5.6"));
    }
  }
  ReportIllegalCrossProducts(inst, call->range.start, ctx);
}

bool IsNamePath(const Expr* e) {
  if (e->kind == ExprKind::kIdentifier) return true;
  if (e->kind == ExprKind::kMemberAccess) {
    return e->lhs != nullptr && IsNamePath(e->lhs);
  }
  if (e->kind == ExprKind::kSelect && e->index_end == nullptr) {
    return e->base != nullptr && IsNamePath(e->base);
  }
  return false;
}

CovergroupInstance* InstanceHeldBy(const Expr* e, SimContext& ctx,
                                   Arena& arena) {
  if (!IsNamePath(e)) return nullptr;
  return ctx.Covergroups().Held(EvalExpr(e, ctx, arena).ToUint64());
}

CovergroupInstance* InstanceNamed(const Expr* e, SimContext& ctx,
                                  Arena& arena) {
  CovergroupTable& table = ctx.Covergroups();
  if (e->kind == ExprKind::kIdentifier) {
    ClassObject* self = ctx.CurrentThis();
    if (self != nullptr &&
        table.Embedded(self->LevelRunning(ctx.CurrentMethodClass()), e->text) !=
            nullptr) {
      return table.FindEmbedded(self, e->text);
    }
  } else if (e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution) {
    ClassObject* owner = ObjectNamed(e->lhs, ctx, arena);
    if (owner != nullptr && table.Embedded(owner->type, e->rhs->text)) {
      return table.FindEmbedded(owner, e->rhs->text);
    }
  }
  return InstanceHeldBy(e, ctx, arena);
}

CovergroupTarget TargetNamed(const Expr* e, SimContext& ctx, Arena& arena) {
  if (CovergroupInstance* inst = InstanceNamed(e, ctx, arena)) {
    return {inst, nullptr, nullptr};
  }
  if (e->kind != ExprKind::kMemberAccess || e->is_scope_resolution) return {};
  CovergroupInstance* inst = InstanceNamed(e->lhs, ctx, arena);
  if (inst == nullptr) return {};
  std::string_view item = e->rhs->text;
  for (SampledCoverpoint& point : inst->points) {
    if (point.point->name == item) return {inst, &point, nullptr};
  }
  for (SampledCross& cross : inst->crosses) {
    if (inst->group->crosses[cross.index].name == item) {
      return {inst, nullptr, &cross};
    }
  }
  return {};
}

void StrobeSample(CovergroupInstance& inst, SimContext& ctx, Arena& arena) {
  if (inst.strobe_pending) return;
  inst.strobe_pending = true;
  std::shared_ptr<Process> caller = SnapshotCallingProcess(ctx);
  auto* event = ctx.GetScheduler().GetEventPool().Acquire();
  event->callback = [&inst, caller, &ctx, &arena]() {
    CallerStandIn stand_in(caller.get(), ctx);
    inst.strobe_pending = false;
    SampleInstance(inst, EmptyCall(arena), ctx, arena);
  };
  ctx.GetScheduler().ScheduleEvent(ctx.CurrentTime(), Region::kPostponed,
                                   event);
}

Logic4Vec RunGroupMethod(std::string_view method, CovergroupInstance& inst,
                         const Expr* call, SimContext& ctx, Arena& arena) {
  if (method == "sample") {
    if (call->is_coverage_event_sample && inst.group->type_option.strobe) {
      StrobeSample(inst, ctx, arena);
    } else {
      SampleInstance(inst, call, ctx, arena);
    }
  } else if (method == "start") {
    CoverageDB::Start(inst.group);
  } else if (method == "stop") {
    CoverageDB::Stop(inst.group);
  } else if (method == "set_inst_name" && !call->args.empty()) {
    CoverageDB::SetInstName(
        inst.group, Logic4VecToString(EvalExpr(call->args[0], ctx, arena)));
  }
  return MakeLogic4VecVal(arena, 1, 0);
}

bool SwitchItemCollection(const CovergroupTarget& target, bool start) {
  bool& collecting =
      target.point != nullptr
          ? target.point->point->collecting
          : target.inst->group->crosses[target.cross->index].collecting;
  collecting = start;
  return true;
}

bool RunCovergroupMethod(const CovergroupTarget& target, const Expr* call,
                         SimContext& ctx, Arena& arena, Logic4Vec& out) {
  std::string_view method = call->lhs->rhs->text;
  if (method == "get_coverage" || method == "get_inst_coverage") {
    out =
        ReportCoverage(target, call, method == "get_inst_coverage", ctx, arena);
    return true;
  }
  out = MakeLogic4VecVal(arena, 1, 0);
  if (target.point != nullptr || target.cross != nullptr) {
    return (method == "start" || method == "stop") &&
           SwitchItemCollection(target, method == "start");
  }
  out = RunGroupMethod(method, *target.inst, call, ctx, arena);
  return true;
}

bool IsCovergroupMethod(std::string_view method) {
  return method == "sample" || method == "get_coverage" ||
         method == "get_inst_coverage" || method == "set_inst_name" ||
         method == "start" || method == "stop";
}

SimCoroutine SamplingCoroutine(const Stmt* wait, SimContext& ctx,
                               Arena& arena) {
  while (!ctx.StopRequested()) {
    if (co_await ExecStmt(wait, ctx, arena) != StmtResult::kDone) break;
  }
}

const Stmt* SamplingWait(const CovergroupDecl& decl, std::string_view holder,
                         Arena& arena) {
  auto* access = arena.Create<Expr>();
  access->kind = ExprKind::kMemberAccess;
  access->lhs = arena.Create<Expr>();
  access->lhs->kind = ExprKind::kIdentifier;
  access->lhs->text = holder;
  access->rhs = arena.Create<Expr>();
  access->rhs->kind = ExprKind::kIdentifier;
  access->rhs->text = "sample";
  auto* call = arena.Create<Expr>();
  call->kind = ExprKind::kCall;
  call->lhs = access;
  call->is_coverage_event_sample = true;
  auto* sample = arena.Create<Stmt>();
  sample->kind = StmtKind::kExprStmt;
  sample->expr = call;
  auto* wait = arena.Create<Stmt>();
  wait->kind = StmtKind::kEventControl;
  wait->events = decl.event.clocking;
  wait->body = sample;
  return wait;
}

void StartSampling(Process* p, const Stmt* wait, SimContext& ctx,
                   Arena& arena) {
  p->kind = ProcessKind::kAlways;
  ctx.GetScheduler().NoteCarrier(p);
  p->rng_seed = ctx.DrawSeedForChild();
  p->coro = SamplingCoroutine(wait, ctx, arena).Release();
  auto* start = ctx.GetScheduler().GetEventPool().Acquire();
  start->callback = [p, &ctx]() {
    ctx.SetCurrentProcess(p);
    p->Resume();
  };
  ctx.GetScheduler().ScheduleEvent(ctx.CurrentTime(), Region::kActive, start);
}

void StartEmbeddedSampling(const CovergroupInstance& inst, SimContext& ctx,
                           Arena& arena) {
  auto* p = arena.Create<Process>();
  if (const Process* building = ctx.CurrentProcess()) {
    p->inst_prefix = building->inst_prefix;
    p->gen_prefixes = building->gen_prefixes;
    p->gen_block_name = building->gen_block_name;
    p->program_block_id = building->program_block_id;
  }
  p->saved_this_stack = {ctx.GetClassObject(inst.owner_handle)};
  p->saved_method_class_stack = {ClassDeclaringEvent(inst)};
  StartSampling(p, SamplingWait(*inst.decl, inst.decl->name, arena), ctx,
                arena);
}

}  // namespace

void StartHeldSampling(const CovergroupDecl& decl, std::string_view holder,
                       SimContext& ctx, Arena& arena) {
  auto* p = arena.Create<Process>();
  p->saved_scope_stack.emplace_back().package =
      ctx.Covergroups().PackageOf(&decl);
  StartSampling(p, SamplingWait(decl, holder, arena), ctx, arena);
}

std::string CoverpointName(const CoverPointDecl& cp, size_t index) {
  if (!cp.label.empty()) return std::string(cp.label);
  if (cp.expr->kind == ExprKind::kIdentifier) return std::string(cp.expr->text);
  return std::format("__coverpoint_{}", index);
}

ClassObject* ObjectNamed(const Expr* e, SimContext& ctx, Arena& arena) {
  if (e->kind != ExprKind::kIdentifier) return nullptr;
  if (e->text == "this") return ctx.CurrentThis();
  if (ctx.GetVariableClassType(e->text).empty()) return nullptr;
  return ctx.GetClassObject(EvalExpr(e, ctx, arena).ToUint64());
}

void BuildCoverpoint(CovergroupInstance& inst, const CoverPointDecl& decl,
                     size_t index, SimContext& ctx, Arena& arena) {
  const CoverGroup& group = *inst.group;
  SampledCoverpoint point;
  point.point =
      CoverageDB::AddCoverPoint(inst.group, CoverpointName(decl, index));
  point.expr = decl.expr;
  point.iff = decl.iff;
  point.declaring_class = ctx.CurrentMethodClass();
  SetPointType(point, decl, ctx, arena);
  point.option.at_least = group.options.at_least;
  point.option.auto_bin_max = group.options.auto_bin_max;
  point.option.detect_overlap = group.options.detect_overlap;
  point.type_option.real_interval = group.type_option.real_interval;
  for (const BinsOrOptions& bins : decl.bins) {
    if (bins.kind == BinsOrOptionsKind::kOption) {
      ApplyPointOption(point, bins.option, ctx, arena);
    }
  }
  point.point->auto_bin_count =
      static_cast<uint32_t>(std::max(0, point.option.auto_bin_max));
  point.point->weight = point.option.weight;
  inst.points.push_back(std::move(point));
  BuildCoverpointBins(inst, inst.points.back(), decl, ctx, arena);
}

CovergroupInstance* CovergroupTable::Create(std::string_view key,
                                            bool embedded) {
  std::string unique(key);
  if (!embedded) unique += std::format("#{}", instances_.size());
  CovergroupInstance* inst = &instances_[unique];
  if (!identities_.contains(inst)) {
    constexpr uint64_t kHandleTag = 0xC6000000;
    uint64_t identity = kHandleTag | identities_.size();
    identities_[inst] = identity;
    held_[identity] = inst;
  }
  return inst;
}

uint64_t CovergroupTable::IdentityOf(const CovergroupInstance* inst) const {
  return identities_.at(inst);
}

CovergroupInstance* CovergroupTable::Held(uint64_t identity) const {
  auto it = held_.find(identity);
  return it == held_.end() ? nullptr : it->second;
}

std::string CovergroupTable::EmbeddedKey(const ClassObject* owner,
                                         std::string_view name) {
  return std::format("{}.{}", owner->handle, name);
}

namespace {

std::string ItemName(const CoverageSpecOrOption& item, size_t index) {
  if (item.kind == CoverageSpecKind::kCoverPoint)
    return CoverpointName(*item.cover_point, index);
  if (item.kind == CoverageSpecKind::kCoverCross)
    return std::string(item.cover_cross->label);
  return {};
}

CovergroupDecl ComposeDerived(const CovergroupDecl& base,
                              const CovergroupDecl& derived) {
  CovergroupDecl out = base;
  out.items.clear();
  for (size_t i = 0; i < base.items.size(); ++i) {
    const CoverageSpecOrOption& item = base.items[i];
    std::string name = ItemName(item, i);
    bool overridden = false;
    for (size_t j = 0; j < derived.items.size() && !name.empty(); ++j) {
      overridden = overridden || (derived.items[j].kind == item.kind &&
                                  ItemName(derived.items[j], j) == name);
    }
    if (!overridden) out.items.push_back(item);
  }
  out.items.insert(out.items.end(), derived.items.begin(), derived.items.end());
  return out;
}

const CovergroupDecl* NextOfName(
    const std::vector<std::pair<std::string_view, const CovergroupDecl*>>&
        embedded,
    size_t i) {
  for (size_t j = i + 1; j < embedded.size(); ++j) {
    if (embedded[j].first == embedded[i].first) return embedded[j].second;
  }
  return nullptr;
}

const CovergroupDecl* ComposedOnce(ComposedCovergroups& composed,
                                   const CovergroupDecl& base,
                                   const CovergroupDecl& derived) {
  auto [it, inserted] = composed.try_emplace({&derived, &base});
  if (inserted) it->second = ComposeDerived(base, derived);
  return &it->second;
}

std::vector<std::pair<std::string_view, const CovergroupDecl*>>
EmbeddedCovergroups(const ClassTypeInfo* type, ComposedCovergroups& composed) {
  std::vector<std::pair<std::string_view, const CovergroupDecl*>> embedded;
  for (; type != nullptr; type = type->parent) {
    if (type->decl == nullptr) continue;
    for (const ClassMember* member : type->decl->members) {
      if (member->kind == ClassMemberKind::kCovergroup) {
        embedded.emplace_back(member->name, member->covergroup);
      }
    }
  }
  for (size_t i = embedded.size(); i-- > 0;) {
    if (embedded[i].second->extends_base.empty()) continue;
    if (const CovergroupDecl* base = NextOfName(embedded, i)) {
      embedded[i].second = ComposedOnce(composed, *base, *embedded[i].second);
    }
  }
  return embedded;
}

}  // namespace

const CovergroupDecl* CovergroupTable::Embedded(const ClassTypeInfo* type,
                                                std::string_view name) {
  auto [it, inserted] = embedded_.try_emplace(type);
  if (inserted) it->second = EmbeddedCovergroups(type, composed_);
  for (const auto& [kEmbedded, kDecl] : it->second) {
    if (kEmbedded == name) return kDecl;
  }
  return nullptr;
}

CovergroupInstance* CovergroupTable::FindEmbedded(const ClassObject* owner,
                                                  std::string_view name) {
  auto it = instances_.find(EmbeddedKey(owner, name));
  return it != instances_.end() ? &it->second : nullptr;
}

void CovergroupTable::Declare(const Variable* v, const CovergroupDecl* decl) {
  declared_[v] = decl;
}

void CovergroupTable::DeclareInScope(const Variable* v,
                                     const CovergroupDecl* decl,
                                     GenBlockSubroutineScope scope) {
  Declare(v, decl);
  scopes_[v] = std::move(scope);
}

const CovergroupDecl* CovergroupTable::DeclaredOf(const Variable* v) const {
  auto it = declared_.find(v);
  return it == declared_.end() ? nullptr : it->second;
}

const GenBlockSubroutineScope* CovergroupTable::ScopeOf(
    const Variable* v) const {
  auto it = scopes_.find(v);
  return it == scopes_.end() ? nullptr : &it->second;
}

void CovergroupTable::RecordNesting(const RtlirGenBlockCovergroup& nested) {
  nesting_[nested.decl][std::string(nested.gen_block_prefix)] =
      nested.gen_block_consts;
}

void CovergroupTable::RecordPackage(const CovergroupDecl* decl,
                                    std::string_view package) {
  packages_[decl] = package;
}

std::string_view CovergroupTable::PackageOf(const CovergroupDecl* decl) const {
  auto it = packages_.find(decl);
  return it == packages_.end() ? std::string_view{} : it->second;
}

std::string_view CovergroupTable::PackageOf(
    const CovergroupInstance& inst) const {
  return inst.declaring_class != nullptr ? inst.declaring_class->package
                                         : PackageOf(inst.decl);
}

GenBlockSubroutineScope CovergroupTable::DeclaringScope(
    const CovergroupDecl* decl, GenBlockSubroutineScope scope) const {
  auto it = nesting_.find(decl);
  while (!scope.gen_prefixes.empty()) {
    if (it != nesting_.end()) {
      auto block = it->second.find(scope.gen_prefixes.back());
      if (block != it->second.end()) {
        scope.consts = block->second;
        return scope;
      }
    }
    scope.gen_prefixes.pop_back();
    size_t last = scope.gen_block_name.rfind('.');
    scope.gen_block_name.resize(last == std::string::npos ? 0 : last);
  }
  scope.consts.clear();
  return scope;
}

void CovergroupTable::Record(const CovergroupInstance& inst) {
  built_.push_back({inst.decl, inst.declaring_class, inst.group});
}

void CovergroupTable::WatchBlockEvents(CovergroupInstance* inst,
                                       std::string scope) {
  for (const auto& watcher : block_watchers_) {
    if (watcher.second == inst) return;
  }
  block_watchers_.emplace_back(std::move(scope), inst);
}

const ClassTypeInfo* CovergroupTable::DeclaringClass(
    const ClassTypeInfo* type, const CovergroupDecl* decl) {
  const ClassTypeInfo* found = type;
  for (const ClassTypeInfo* t = type->parent;
       t != nullptr && Embedded(t, decl->name) == decl; t = t->parent) {
    found = t;
  }
  return found;
}

std::vector<const CoverGroup*> CovergroupTable::InstancesOf(
    const CovergroupDecl* decl, const ClassTypeInfo* declaring_class) const {
  std::vector<const CoverGroup*> groups;
  for (const BuiltInstance& built : built_) {
    if (built.decl == decl && built.declaring_class == declaring_class) {
      groups.push_back(built.group);
    }
  }
  return groups;
}

static GenBlockSubroutineScope BuildersScope(SimContext& ctx) {
  const Process* building = ctx.CurrentProcess();
  return {ctx.ActiveInstancePrefix(),
          ctx.ActiveGenBlocks(),
          {},
          building != nullptr ? building->gen_block_name
                              : std::string(ctx.LoweringGenBlockName()),
          {}};
}

static GenBlockSubroutineScope ScopeOfNewInstance(const CovergroupSite& site,
                                                  SimContext& ctx) {
  if (site.owner != nullptr) return BuildersScope(ctx);
  return ctx.Covergroups().DeclaringScope(
      site.decl, site.scope != nullptr ? *site.scope : BuildersScope(ctx));
}

CovergroupInstance* BuildCovergroupInstance(const CovergroupSite& site,
                                            const Expr* new_call,
                                            SimContext& ctx, Arena& arena) {
  const CovergroupDecl& decl = *site.decl;
  bool first_for_owner =
      site.owner != nullptr &&
      ctx.Covergroups().FindEmbedded(site.owner, decl.name) == nullptr;
  CovergroupInstance* inst =
      ctx.Covergroups().Create(site.key, site.owner != nullptr);
  *inst = CovergroupInstance{};
  inst->decl = &decl;
  if (site.owner != nullptr) {
    inst->owner_handle = site.owner->handle;
    inst->declaring_class =
        ctx.Covergroups().DeclaringClass(site.owner->type, &decl);
  }
  inst->scope = ScopeOfNewInstance(site, ctx);
  inst->group = ctx.CoverageData().CreateGroup(site.key);
  inst->group->options.name = site.key;
  inst->group->type_name = decl.name;
  inst->sample_function =
      FormalsFunction("sample", decl.event.sample_formals, arena);
  const Expr* call = new_call != nullptr ? new_call : EmptyCall(arena);
  CovergroupFrame frame(
      *inst, ctx, arena,
      {{FormalsFunction(decl.name, decl.formals, arena), call},
       {inst->sample_function, EmptyCall(arena)}});
  KeepFormals(*inst, ctx);
  {
    InCovergroupScope in_scope(*inst, ctx);
    BuildItems(*inst, ctx, arena);
  }
  ctx.Covergroups().TakeTypeOptionWrites(*inst);
  ctx.Covergroups().Record(*inst);
  if (first_for_owner && decl.event.kind == CoverageEventKind::kClocking) {
    StartEmbeddedSampling(*inst, ctx, arena);
  }
  if (decl.event.kind == CoverageEventKind::kBlockEvent) {
    ctx.Covergroups().WatchBlockEvents(inst, inst->scope.inst_prefix);
  }
  return inst;
}

void SampleAtBlockEvent(std::string_view scope, bool is_begin, SimContext& ctx,
                        Arena& arena) {
  const auto& watchers = ctx.Covergroups().BlockEventWatchers();
  if (watchers.empty()) return;
  std::string prefix = ctx.ActiveInstancePrefix();
  for (size_t i = 0; i < watchers.size(); ++i) {
    CovergroupInstance* inst = watchers[i].second;
    if (watchers[i].first != prefix) continue;
    bool named = std::ranges::any_of(
        inst->decl->event.block_event, [&](const BlockEventTerm& term) {
          return term.is_begin == is_begin && !term.path.empty() &&
                 term.path.back() == scope;
        });
    if (named) SampleInstance(*inst, EmptyCall(arena), ctx, arena);
  }
}

bool TryCovergroupOptionAssign(const Stmt* stmt, SimContext& ctx,
                               Arena& arena) {
  if (TryCovergroupTypeOptionAssign(stmt, ctx, arena)) return true;
  const Expr* lhs = stmt->lhs;
  if (lhs->kind != ExprKind::kMemberAccess ||
      lhs->lhs->kind != ExprKind::kMemberAccess ||
      lhs->lhs->rhs->text != "option" || ctx.Covergroups().Empty()) {
    return false;
  }
  CovergroupTarget target = TargetNamed(lhs->lhs->lhs, ctx, arena);
  if (target.inst == nullptr) return false;
  Logic4Vec value = EvalExpr(stmt->rhs, ctx, arena);
  std::string_view member = lhs->rhs->text;
  if (!OptionValueAccepted(member, value, stmt->rhs->range.start, ctx)) {
    return true;
  }
  if (target.point != nullptr) {
    WritePointOption(*target.point, member, value);
  } else if (target.cross != nullptr) {
    WriteCrossOption(*target.inst, *target.cross, member, value);
  } else {
    WriteGroupOption(*target.inst, member, value);
  }
  return true;
}

bool TryEvalCovergroupMethodCall(const Expr* expr, SimContext& ctx,
                                 Arena& arena, Logic4Vec& out) {
  const Expr* access = expr->lhs;
  if (access == nullptr || access->kind != ExprKind::kMemberAccess ||
      !IsCovergroupMethod(access->rhs->text)) {
    return false;
  }
  if (access->is_scope_resolution) {
    return TryEvalTypeCoverageCall(expr, ctx, arena, out);
  }
  if (ctx.Covergroups().Empty()) return false;
  CovergroupTarget target = TargetNamed(access->lhs, ctx, arena);
  if (target.inst == nullptr) return false;
  return RunCovergroupMethod(target, expr, ctx, arena, out);
}

bool TryEvalCovergroupMethodOnHandle(const Logic4Vec& handle, const Expr* expr,
                                     SimContext& ctx, Arena& arena,
                                     Logic4Vec& out) {
  if (!IsCovergroupMethod(expr->lhs->rhs->text)) return false;
  CovergroupInstance* inst = ctx.Covergroups().Held(handle.ToUint64());
  if (inst == nullptr) return false;
  return RunCovergroupMethod({inst, nullptr, nullptr}, expr, ctx, arena, out);
}

bool TryEvalCovergroupOptionRead(const Expr* expr, SimContext& ctx,
                                 Arena& arena, Logic4Vec& out) {
  const Expr* access = expr->lhs;
  if (access != nullptr && access->is_scope_resolution) {
    return TryEvalCovergroupTypeOptionRead(expr, ctx, arena, out);
  }
  if (expr->rhs == nullptr || access == nullptr ||
      access->kind != ExprKind::kMemberAccess || access->rhs == nullptr ||
      (access->rhs->text != "option" && access->rhs->text != "type_option") ||
      ctx.Covergroups().Empty()) {
    return false;
  }
  CovergroupTarget target = TargetNamed(access->lhs, ctx, arena);
  if (target.inst == nullptr) return false;
  bool type_option = access->rhs->text == "type_option";
  std::string_view member = expr->rhs->text;
  if (target.point != nullptr) {
    return ReadPointOption(*target.point, type_option, member, arena, out);
  }
  if (target.cross != nullptr) {
    return ReadCrossOption(target.inst->group->crosses[target.cross->index],
                           type_option, member, arena, out);
  }
  return ReadGroupOption(*target.inst->group, type_option, member, arena, out);
}

}  // namespace delta
