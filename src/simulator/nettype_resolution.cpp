#include "simulator/nettype_resolution.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/rtlir.h"
#include "parser/ast_expr.h"
#include "simulator/eval_call_result.h"
#include "simulator/evaluation.h"
#include "simulator/net.h"
#include "simulator/scheduler.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/variable.h"

namespace delta {
namespace {

constexpr std::string_view kDriversName = "$nettype.drivers";

Expr* Identifier(std::string_view text, Arena& arena) {
  auto* id = arena.Create<Expr>();
  id->kind = ExprKind::kIdentifier;
  id->text = text;
  return id;
}

Expr* ScopedName(std::string_view qualified, Arena& arena) {
  size_t sep = qualified.find("::");
  Expr* name = Identifier(qualified.substr(0, sep), arena);
  while (sep != std::string_view::npos) {
    const size_t kStart = sep + 2;
    sep = qualified.find("::", kStart);
    auto* access = arena.Create<Expr>();
    access->kind = ExprKind::kMemberAccess;
    access->lhs = name;
    access->rhs = Identifier(qualified.substr(kStart, sep - kStart), arena);
    access->is_scope_resolution = true;
    name = access;
  }
  return name;
}

Expr* DriversCall(std::string_view func_name, Arena& arena) {
  auto* call = arena.Create<Expr>();
  call->kind = ExprKind::kCall;
  if (func_name.find("::") == std::string_view::npos) {
    call->callee = func_name;
  } else {
    call->lhs = ScopedName(func_name, arena);
  }
  call->args.push_back(Identifier(kDriversName, arena));
  return call;
}

class ResolutionScope {
 public:
  explicit ResolutionScope(SimContext& ctx)
      : ctx_(ctx), outer_(ctx.SwapScopeStack({})) {}
  ~ResolutionScope() { ctx_.SwapScopeStack(std::move(outer_)); }
  ResolutionScope(const ResolutionScope&) = delete;
  ResolutionScope& operator=(const ResolutionScope&) = delete;

 private:
  SimContext& ctx_;
  std::vector<Scope> outer_;
};

struct NettypeArrayGroup {
  std::vector<Net*> leaves;
  std::vector<FixedDimShape> dims;
  std::vector<size_t> positions;
  std::vector<size_t> by_position;
  Expr* call = nullptr;
  uint32_t width = 0;
  bool is_4state = true;
  bool is_signed = false;
  std::optional<ReturnedAggregate> held;
};

std::vector<size_t> PositionsOf(const std::vector<FixedDimShape>& dims,
                                size_t count) {
  std::vector<size_t> positions(count);
  for (size_t i = 0; i < count; ++i) {
    size_t rest = i;
    size_t stride = 1;
    for (size_t m = dims.size(); m-- > 0;) {
      const size_t kAscending = rest % dims[m].size;
      rest /= dims[m].size;
      const size_t kPos =
          dims[m].descending ? dims[m].size - 1 - kAscending : kAscending;
      positions[i] += kPos * stride;
      stride *= dims[m].size;
    }
  }
  return positions;
}

std::vector<std::vector<Logic4Vec>> DriverRows(const NettypeArrayGroup& group,
                                               Arena& arena) {
  const size_t kLeaves = group.leaves.size();
  const std::vector<Logic4Vec> kUndriven(kLeaves, MakeAllX(arena, group.width));
  std::vector<std::vector<Logic4Vec>> rows;
  for (size_t i = 0; i < kLeaves; ++i) {
    const Net& leaf = *group.leaves[i];
    std::vector<Logic4Vec> all = leaf.drivers;
    all.insert(all.end(), leaf.switch_drivers.begin(),
               leaf.switch_drivers.end());
    rows.resize(std::max(rows.size(), all.size()), kUndriven);
    for (size_t k = 0; k < all.size(); ++k) rows[k][i] = all[k];
  }
  return rows;
}

void ShapeRowsBelow(QueueObject* q, const std::vector<FixedDimShape>& dims,
                    size_t from) {
  if (from >= dims.size()) return;
  q->elements_are_queues = true;
  q->nested_queue_levels = static_cast<uint32_t>(dims.size() - from - 1);
  q->element_array_size = dims[from].size;
  q->element_array_lo = dims[from].lo;
  q->element_array_descending = dims[from].descending;
  q->element_inner_dims.assign(
      dims.begin() + static_cast<std::ptrdiff_t>(from) + 1, dims.end());
}

struct DriverRowSite {
  const NettypeArrayGroup& group;
  const std::vector<Logic4Vec>& values;
  Arena& arena;
};

QueueObject* RowOfDriver(const DriverRowSite& site, size_t level,
                         size_t prefix) {
  const NettypeArrayGroup& group = site.group;
  const FixedDimShape& dim = group.dims[level];
  const bool kInner = level + 1 < group.dims.size();
  auto* row = site.arena.Create<QueueObject>();
  row->elem_width = group.width;
  row->is_4state = group.is_4state;
  row->is_signed = group.is_signed;
  row->index_lo = dim.lo;
  row->index_descending = dim.descending;
  ShapeRowsBelow(row, group.dims, level + 1);
  for (size_t p = 0; p < dim.size; ++p) {
    const size_t kAt = prefix * dim.size + p;
    row->elements.push_back(kInner ? MakeAllX(site.arena, group.width)
                                   : site.values[group.by_position[kAt]]);
  }
  row->AssignFreshIds();
  for (size_t p = 0; kInner && p < dim.size; ++p) {
    row->element_queues[row->ElementQueueKeyAt(p)] =
        RowOfDriver(site, level + 1, prefix * dim.size + p);
  }
  return row;
}

void BindDriverRows(const NettypeArrayGroup& group, SimContext& ctx,
                    Arena& arena) {
  const std::vector<std::vector<Logic4Vec>> kRows = DriverRows(group, arena);
  QueueObject* q = ctx.CreateQueue(kDriversName, group.width);
  q->elements.assign(kRows.size(), MakeLogic4VecVal(arena, group.width, 0));
  q->AssignFreshIds();
  ShapeRowsBelow(q, group.dims, 0);
  for (size_t k = 0; k < kRows.size(); ++k) {
    q->element_queues[q->ElementQueueKeyAt(k)] =
        RowOfDriver(DriverRowSite{group, kRows[k], arena}, 0, 0);
  }
  ArrayInfo info;
  info.is_dynamic = true;
  info.elem_width = group.width;
  ctx.RegisterArray(kDriversName, info);
}

Logic4Vec ResolveArrayGroup(NettypeArrayGroup& group, size_t own,
                            SimContext& ctx, Arena& arena) {
  if (group.held) return group.held->elements[group.positions[own]];
  std::optional<ReturnedAggregate> returned;
  {
    const ResolutionScope kScope(ctx);
    BindDriverRows(group, ctx, arena);
    EvalWithReturnedAggregate(group.call, ctx, arena, returned);
  }
  ReturnedAggregate result = returned.value_or(ReturnedAggregate{});
  result.elements.resize(group.leaves.size(),
                         ElementOfReturnedAggregate(result, -1, arena));
  group.held = std::move(result);
  for (size_t i = 0; i < group.leaves.size(); ++i) {
    if (i != own) group.leaves[i]->Resolve(arena);
  }
  Logic4Vec own_value = group.held->elements[group.positions[own]];
  group.held.reset();
  return own_value;
}

}  // namespace

void ResolveNettypeArrayAsAWhole(std::vector<Net*> leaves,
                                 std::span<const RtlirUnpackedDim> dims,
                                 const RtlirNet& net, SimContext& ctx) {
  if (net.resolve_func.empty()) return;
  Arena& arena = ctx.GetArena();
  auto* group = arena.Create<NettypeArrayGroup>();
  for (const RtlirUnpackedDim& dim : dims) {
    group->dims.push_back(
        FixedDimShape{dim.Size(), dim.Low(), dim.left > dim.right});
  }
  group->positions = PositionsOf(group->dims, leaves.size());
  group->by_position.resize(leaves.size());
  for (size_t i = 0; i < leaves.size(); ++i)
    group->by_position[group->positions[i]] = i;
  group->leaves = std::move(leaves);
  group->call = DriversCall(net.resolve_func, arena);
  group->width = net.width;
  group->is_4state = group->leaves.front()->resolved->is_4state;
  group->is_signed = group->leaves.front()->resolved->is_signed;
  for (size_t i = 0; i < group->leaves.size(); ++i) {
    group->leaves[i]->resolve_hook =
        [&ctx, group, i](const std::vector<Logic4Vec>&, Arena& call_arena) {
          return ResolveArrayGroup(*group, i, ctx, call_arena);
        };
  }
}

void AttachNettypeResolution(Net& net, std::string_view func_name,
                             SimContext& ctx) {
  if (func_name.empty()) return;
  Expr* call = DriversCall(func_name, ctx.GetArena());
  uint32_t width = net.resolved != nullptr ? net.resolved->value.width : 0;
  net.resolve_hook = [&ctx, call, width](const std::vector<Logic4Vec>& drivers,
                                         Arena& arena) {
    const ResolutionScope kScope(ctx);
    QueueObject* q = ctx.CreateQueue(kDriversName, width);
    q->elements = drivers;
    ArrayInfo info;
    info.is_dynamic = true;
    info.elem_width = width;
    ctx.RegisterArray(kDriversName, info);
    return EvalExpr(call, ctx, arena);
  };
  Scheduler& sched = ctx.GetScheduler();
  Event* event = sched.GetEventPool().Acquire();
  event->kind = EventKind::kEvaluation;
  event->callback = [&net, &ctx]() { net.Resolve(ctx.GetArena()); };
  sched.ScheduleEvent(SimTime{0}, Region::kActive, event);
}

bool ResolveThroughNettypeFunction(Net& net, Arena& arena) {
  if (!net.is_user_nettype || !net.resolve_hook) return false;
  std::vector<Logic4Vec> all = net.drivers;
  all.insert(all.end(), net.switch_drivers.begin(), net.switch_drivers.end());
  net.resolved->value = net.resolve_hook(all, arena);
  net.resolved->NotifyWatchers();
  return true;
}

}  // namespace delta
