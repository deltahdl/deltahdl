#include <algorithm>
#include <cstdint>
#include <string>
#include <tuple>
#include <utility>

#include "common/arena.h"
#include "elaborator/queue_dim.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/class_specialization.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/instance_prefix_override.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

namespace {

bool IsWrittenLiteral(const Expr* bound) {
  return bound == nullptr || bound->kind == ExprKind::kIntegerLiteral;
}

bool IsRange(const Expr* dim) {
  return dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon;
}

bool DimTakesFolding(const Expr* dim, SimContext& ctx) {
  if (dim == nullptr || IsQueueDim(dim) || IsAssocIndexDim(dim, ctx))
    return false;
  if (IsRange(dim))
    return !IsWrittenLiteral(dim->lhs) || !IsWrittenLiteral(dim->rhs);
  return !IsWrittenLiteral(dim);
}

bool TypeTakesFolding(const DataType& type) {
  if (!IsWrittenLiteral(type.packed_dim_left) ||
      !IsWrittenLiteral(type.packed_dim_right))
    return true;
  return std::ranges::any_of(type.extra_packed_dims, [](const auto& dim) {
    return !IsWrittenLiteral(dim.first) || !IsWrittenLiteral(dim.second);
  });
}

bool FormalTakesFolding(const FunctionArg& formal, SimContext& ctx) {
  return TypeTakesFolding(formal.data_type) ||
         std::ranges::any_of(formal.unpacked_dims, [&ctx](const Expr* dim) {
           return DimTakesFolding(dim, ctx);
         });
}

Expr* FoldedDim(Expr* dim, SimContext& ctx, Arena& arena) {
  if (!DimTakesFolding(dim, ctx)) return dim;
  if (!IsRange(dim)) return WrittenBound(dim, ctx, arena);
  auto* range = arena.Create<Expr>(*dim);
  range->lhs = WrittenBound(dim->lhs, ctx, arena);
  range->rhs = WrittenBound(dim->rhs, ctx, arena);
  return range;
}

}  // namespace

FunctionArg FoldedFormal(const FunctionArg& formal, SimContext& ctx,
                         Arena& arena) {
  InstancePrefixOverride in_callee(ctx.InstancePrefixOverride(),
                                   CalleeInstancePrefix(ctx));
  FunctionArg folded = formal;
  folded.data_type =
      WithWrittenBoundsFolded({formal.data_type}, ctx, arena).front();
  for (Expr*& dim : folded.unpacked_dims) dim = FoldedDim(dim, ctx, arena);
  return folded;
}

const FunctionArg& FormalSeenFromCallee(const FunctionArg& formal,
                                        SimContext& ctx, Arena& arena) {
  if (!FormalTakesFolding(formal, ctx)) return formal;
  CalleeFormalKey key(&formal, ctx.CurrentMethodClass(),
                      CalleeInstancePrefix(ctx));
  auto& folded = ctx.CalleeFormals();
  auto it = folded.find(key);
  if (it == folded.end())
    it = folded.emplace(std::move(key), FoldedFormal(formal, ctx, arena)).first;
  return it->second;
}

uint32_t FormalWidthSeenFromCallee(const DataType& type, SimContext& ctx,
                                   Arena& arena) {
  InstancePrefixOverride in_callee(ctx.InstancePrefixOverride(),
                                   CalleeInstancePrefix(ctx));
  return EvalFormalArgWidth(type, ctx, arena);
}

}  // namespace delta
