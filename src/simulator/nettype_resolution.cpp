#include "simulator/nettype_resolution.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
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
  std::vector<int64_t> indices;
  Expr* call = nullptr;
  uint32_t width = 0;
  bool is_4state = true;
  bool is_signed = false;
  int64_t lo = 0;
  bool descending = false;
  std::optional<ReturnedAggregate> held;
};

std::vector<std::vector<Logic4Vec>> DriverRows(const NettypeArrayGroup& group) {
  std::vector<std::vector<Logic4Vec>> rows;
  for (const Net* leaf : group.leaves) {
    std::vector<Logic4Vec> all = leaf->drivers;
    all.insert(all.end(), leaf->switch_drivers.begin(),
               leaf->switch_drivers.end());
    rows.resize(std::max(rows.size(), all.size()));
    for (size_t k = 0; k < all.size(); ++k) rows[k].push_back(all[k]);
  }
  return rows;
}

QueueObject* RowOfDriver(const NettypeArrayGroup& group,
                         std::vector<Logic4Vec> values, Arena& arena) {
  auto* row = arena.Create<QueueObject>();
  row->elem_width = group.width;
  row->is_4state = group.is_4state;
  row->is_signed = group.is_signed;
  row->elements = std::move(values);
  row->index_lo = group.lo;
  row->index_descending = group.descending;
  row->AssignFreshIds();
  return row;
}

void BindDriverRows(const NettypeArrayGroup& group, SimContext& ctx,
                    Arena& arena) {
  std::vector<std::vector<Logic4Vec>> rows = DriverRows(group);
  QueueObject* q = ctx.CreateQueue(kDriversName, group.width);
  q->elements.assign(rows.size(), MakeLogic4VecVal(arena, group.width, 0));
  q->AssignFreshIds();
  q->elements_are_queues = true;
  q->element_array_size = static_cast<uint32_t>(group.leaves.size());
  q->element_array_lo = group.lo;
  q->element_array_descending = group.descending;
  for (size_t k = 0; k < rows.size(); ++k) {
    q->element_queues[q->ElementQueueKeyAt(k)] =
        RowOfDriver(group, std::move(rows[k]), arena);
  }
  ArrayInfo info;
  info.is_dynamic = true;
  info.elem_width = group.width;
  ctx.RegisterArray(kDriversName, info);
}

Logic4Vec ResolveArrayGroup(NettypeArrayGroup& group, size_t own,
                            SimContext& ctx, Arena& arena) {
  if (group.held) {
    return ElementOfReturnedAggregate(*group.held, group.indices[own], arena);
  }
  std::optional<ReturnedAggregate> returned;
  {
    const ResolutionScope kScope(ctx);
    BindDriverRows(group, ctx, arena);
    EvalWithReturnedAggregate(group.call, ctx, arena, returned);
  }
  group.held = returned.value_or(ReturnedAggregate{});
  for (size_t i = 0; i < group.leaves.size(); ++i) {
    if (i != own) group.leaves[i]->Resolve(arena);
  }
  Logic4Vec own_value =
      ElementOfReturnedAggregate(*group.held, group.indices[own], arena);
  group.held.reset();
  return own_value;
}

}  // namespace

void ResolveNettypeArrayAsAWhole(std::vector<Net*> leaves,
                                 const RtlirUnpackedDim& dim,
                                 const RtlirNet& net, SimContext& ctx) {
  if (net.resolve_func.empty() || net.nettype_value_dims != 1) return;
  Arena& arena = ctx.GetArena();
  auto* group = arena.Create<NettypeArrayGroup>();
  group->lo = dim.Low();
  group->descending = dim.left > dim.right;
  for (size_t i = 0; i < leaves.size(); ++i)
    group->indices.push_back(group->lo + static_cast<int64_t>(i));
  group->leaves = std::move(leaves);
  if (group->descending) {
    std::ranges::reverse(group->leaves);
    std::ranges::reverse(group->indices);
  }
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
