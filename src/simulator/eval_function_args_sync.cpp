#include <optional>
#include <string_view>

#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/class_event_property.h"
#include "simulator/eval_class_sync.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_semaphore.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

SyncHandle SyncActualOf(const FunctionArg& param, const Expr* actual,
                        const ModuleItem* func, SimContext& ctx, Arena& arena) {
  SyncHandle handle;
  handle.kind =
      SyncKindOfType(param.data_type, ctx.SubroutinePackage(func), ctx);
  if (handle.kind == SyncKind::kNone || actual == nullptr) return handle;
  CalleeScopeAside aside(ctx);
  return ResolveSyncActual(handle.kind, actual, ctx, arena);
}

void BindRefSyncFormal(const FunctionArg& param, const Expr* actual,
                       const ModuleItem* func, SimContext& ctx, Arena& arena) {
  SyncHandle sync = SyncActualOf(param, actual, func, ctx, arena);
  if (sync.kind == SyncKind::kNone) return;
  if (Variable* var = ctx.FindLocalVariable(param.name)) {
    BindSyncFormal(sync, var, ctx);
  }
}

namespace {

class ScopeOfArgument {
 public:
  ScopeOfArgument(const EventArgument& arg, SimContext& ctx) {
    if (arg.actual == nullptr) declared_.emplace(arg.func, ctx);
    aside_.emplace(ctx);
  }

 private:
  std::optional<DeclarationScopeBelow> declared_;
  std::optional<CalleeScopeAside> aside_;
};

const Expr* WrittenFor(const EventArgument& arg) {
  return arg.actual != nullptr ? arg.actual : arg.formal.default_value;
}

std::string_view NameOfEvent(const Expr* written, SimContext& ctx) {
  return StartsAtAClassMember(written, ctx)
             ? std::string_view{}
             : ScopedOrBareTargetKey(written, ctx.GetArena());
}

Variable* EventGivenBy(const Expr* written, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const LhsIndexPin kPin(written, ctx, arena);
  if (Variable* event =
          TriggerTargetEvent(written, NameOfEvent(written, ctx), ctx))
    return event;
  if (written->kind == ExprKind::kSelect) return nullptr;
  return ctx.EventOfIdentity(EvalExpr(written, ctx, arena).ToUint64());
}

bool MergeNamedEvent(const Expr* target, Variable* event, SimContext& ctx) {
  if (target->kind != ExprKind::kIdentifier) return false;
  const std::string_view kName = NameOfEvent(target, ctx);
  if (kName.empty()) return false;
  if (ctx.FindVariable(kName) != event &&
      !ctx.RebindLocalVariable(kName, event))
    ctx.AliasVariable(ctx.StorageKeyOfMark(kName), event);
  return true;
}

}  // namespace

bool TryBindEventFormal(const EventArgument& arg, SimContext& ctx) {
  const FunctionArg& formal = arg.formal;
  if (formal.data_type.kind != DataTypeKind::kEvent ||
      !formal.unpacked_dims.empty())
    return false;
  const Expr* written =
      formal.direction == Direction::kOutput ? nullptr : WrittenFor(arg);
  if (written == nullptr) return false;
  Variable* event = nullptr;
  {
    const ScopeOfArgument kScope(arg, ctx);
    event = EventGivenBy(written, ctx);
  }
  ctx.BindGivenEvent(formal.name,
                     event != nullptr ? event : ctx.NewNullEvent());
  return true;
}

bool TryReturnEventFormal(const EventArgument& arg, Variable* held,
                          SimContext& ctx) {
  const FunctionArg& formal = arg.formal;
  if (formal.data_type.kind != DataTypeKind::kEvent) return false;
  const bool kKept = ctx.EventGivenTo(formal.name) == held;
  if (kKept && formal.direction == Direction::kRef) return true;
  const ScopeOfArgument kScope(arg, ctx);
  return MergeNamedEvent(WrittenFor(arg), held, ctx) || kKept;
}

}  // namespace delta
