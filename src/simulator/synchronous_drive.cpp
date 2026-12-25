#include "simulator/synchronous_drive.h"

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/clocking.h"
#include "simulator/evaluation.h"
#include "simulator/inside_clocking_block.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct DrivenClockvar {
  const ClockingBlock* block = nullptr;
  const ClockingSignal* signal = nullptr;
};

struct SignalContext {
  uint32_t width = 0;
  bool is_real = false;
  const StructTypeInfo* layout = nullptr;
  std::vector<uint32_t> packed_spans;
};

}  // namespace

static DrivenClockvar FindDrivenClockvar(const Expr* clockvar,
                                         SimContext& ctx) {
  const ClockingBlock* block = ResolveClockingBlockOf(clockvar->lhs, ctx);
  if (block == nullptr) return {};
  const ClockingSignal* signal =
      ctx.GetClockingManager()->FindBlockSignal(*block, clockvar->rhs->text);
  if (signal == nullptr || signal->direction == ClockingDir::kInput) return {};
  return {.block = block, .signal = signal};
}

static Expr* IndexLiteral(const Expr* index, SimContext& ctx, Arena& arena) {
  const uint64_t kValue = EvalExpr(index, ctx, arena).ToUint64();
  auto* literal = arena.Create<Expr>();
  literal->kind = ExprKind::kIntegerLiteral;
  literal->range = index->range;
  std::string text = std::to_string(kValue);
  literal->text = {arena.AllocString(text.data(), text.size()), text.size()};
  literal->int_val = kValue;
  return literal;
}

static const Expr* SelectOfTarget(const Expr* select, const Expr* target,
                                  SimContext& ctx, Arena& arena) {
  auto* driven = arena.Create<Expr>(*select);
  driven->base = arena.Create<Expr>(*target);
  driven->index = IndexLiteral(select->index, ctx, arena);
  if (select->index_end != nullptr)
    driven->index_end = IndexLiteral(select->index_end, ctx, arena);
  return driven;
}

static SignalContext ContextOfTarget(const ClockingBlock& block,
                                     const Expr* target, SimContext& ctx,
                                     Arena& arena) {
  InsideClockingBlock in_block(block, ctx);
  const Variable* whole = target->kind == ExprKind::kSelect
                              ? nullptr
                              : ResolveLhsVariable(target, ctx);
  const Logic4Vec kPresent = EvalExpr(target, ctx, arena);
  return {.width = kPresent.is_string ? 0 : LhsContextWidth(target, ctx, arena),
          .is_real = kPresent.is_real,
          .layout = AssignTargetLayout(target, ctx),
          .packed_spans = whole != nullptr ? PackedSpansOf(*whole)
                                           : std::vector<uint32_t>{}};
}

static Logic4Vec EvalForSignal(const Expr* rhs, const SignalContext& signal,
                               SimContext& ctx, Arena& arena) {
  if (signal.layout != nullptr && TakesTargetType(rhs))
    return EvalTaggedOrPlain(rhs, signal.layout, ctx, arena, signal.width);
  if (rhs->kind == ExprKind::kAssignmentPattern) {
    if (auto packed = EvalPackedArrayPattern(rhs, signal.packed_spans,
                                             signal.width, ctx, arena)) {
      return *packed;
    }
  }
  return EvalExpr(rhs, ctx, arena, signal.width);
}

static Logic4Vec EvalDrivenValue(const Stmt* stmt, const SignalContext& signal,
                                 SimContext& ctx, Arena& arena) {
  Logic4Vec value = EvalForSignal(stmt->rhs, signal, ctx, arena);
  if (stmt->rhs->kind == ExprKind::kStreamingConcat) {
    value = FitStreamToTarget(value,
                              {.layout = signal.layout,
                               .width = signal.width,
                               .loc = stmt->lhs->range.start},
                              ctx, arena);
  }
  if (signal.is_real || value.is_real) return value;
  return ResizeToWidth(value, signal.width, arena);
}

bool TrySynchronousDrive(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  const Expr* lhs = stmt->lhs;
  const bool kSelects = lhs->kind == ExprKind::kSelect;
  const Expr* clockvar = kSelects ? lhs->base : lhs;
  if (clockvar->kind != ExprKind::kMemberAccess ||
      ResolveLhsVariable(clockvar, ctx) != nullptr) {
    return false;
  }
  const DrivenClockvar kDriven = FindDrivenClockvar(clockvar, ctx);
  if (kDriven.signal == nullptr) return false;
  const Expr* whole = kDriven.signal->target_expr;
  const Expr* select =
      kSelects ? SelectOfTarget(lhs, whole, ctx, arena) : nullptr;
  const SignalContext kContext =
      ContextOfTarget(*kDriven.block, kSelects ? select : whole, ctx, arena);
  Logic4Snapshot value;
  value.Capture(EvalDrivenValue(stmt, kContext, ctx, arena));
  const uint32_t kCycles =
      stmt->cycle_delay != nullptr
          ? static_cast<uint32_t>(
                EvalExpr(stmt->cycle_delay, ctx, arena).ToUint64())
          : 0;
  ctx.GetClockingManager()->ScheduleCycleDelayedDrive(
      {.block_name = kDriven.block->name,
       .signal_name = kDriven.signal->signal_name,
       .value = std::move(value),
       .cycles = kCycles,
       .target = select},
      ctx, ctx.GetScheduler());
  return true;
}

}  // namespace delta
