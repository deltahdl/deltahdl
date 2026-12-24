#include "simulator/pattern_target.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <iterator>
#include <optional>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_call_result.h"
#include "simulator/evaluation.h"
#include "simulator/operand_type.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

using PatternParts = std::vector<PatternTargetPart>;

static std::optional<PatternParts> PartsOfTarget(Expr* lhs, Expr* rhs,
                                                 SimContext& ctx, Arena& arena);

static const Expr* PositionalPattern(const Expr* expr) {
  const Expr* pattern = UnwrapTypedPattern(expr);
  return pattern->kind == ExprKind::kAssignmentPattern &&
                 pattern->pattern_keys.empty()
             ? pattern
             : nullptr;
}

static bool HoldsKeys(const Expr* pattern) {
  return !pattern->pattern_keys.empty() ||
         std::ranges::any_of(pattern->elements, [](const Expr* item) {
           return (item->kind == ExprKind::kAssignmentPattern ||
                   item->is_pattern_replication) &&
                  HoldsKeys(item);
         });
}

static Expr* TypedByTarget(const Expr* target, Expr* pattern, SimContext& ctx,
                           Arena& arena) {
  auto* typed = arena.Create<Expr>(*target);
  typed->range = pattern->range;
  typed->lhs = pattern;
  const std::string_view kLocalKey = ctx.FindLocalArrayTypeKey(target);
  if (!kLocalKey.empty()) typed->text = kLocalKey;
  return typed;
}

static bool OneForEachItem(const Expr* source, size_t items, size_t given,
                           SimContext& ctx) {
  if (items == given) return true;
  ctx.GetDiag().Error(
      source->range.start,
      std::format("an assignment pattern of {} items on the left cannot take "
                  "the {} elements of the right side",
                  items, given),
      Subclause("10.9.1"));
  return false;
}

static Logic4Vec ValueForItem(Expr* item, Expr* source, SimContext& ctx,
                              Arena& arena) {
  Stmt part;
  part.kind = StmtKind::kBlockingAssign;
  part.range = source->range;
  part.lhs = item;
  part.rhs = source;
  Logic4Vec value = EvalRhsWithStructContext(&part, ctx, arena);
  if (IsConcatLhs(item)) {
    value = ResizeToWidth(RoundedForConcatLhs(item, value, ctx, arena),
                          LhsContextWidth(item, ctx, arena), arena);
  }
  return OwnRhsWords(value, arena);
}

static PatternParts ItemParts(const Expr* target, const Expr* pattern,
                              SimContext& ctx, Arena& arena) {
  const std::vector<const Expr*> kItems =
      SpreadPatternItems(pattern, ctx, arena);
  PatternParts parts;
  if (!OneForEachItem(pattern, target->elements.size(), kItems.size(), ctx))
    return parts;
  for (size_t i = 0; i < kItems.size(); ++i) {
    Expr* item = target->elements[i];
    auto* source = const_cast<Expr*>(kItems[i]);
    if (std::optional<PatternParts> nested =
            PartsOfTarget(item, source, ctx, arena)) {
      std::ranges::move(*nested, std::back_inserter(parts));
    } else {
      parts.push_back(
          {.item = item, .value = ValueForItem(item, source, ctx, arena)});
    }
  }
  return parts;
}

static bool CollectItemsAt(size_t depth, const Expr* target,
                           std::vector<Expr*>& items) {
  const Expr* pattern = PositionalPattern(target);
  if (pattern == nullptr) return false;
  if (depth == 1) {
    items.insert(items.end(), pattern->elements.begin(),
                 pattern->elements.end());
    return true;
  }
  return std::ranges::all_of(pattern->elements, [&](const Expr* row) {
    return CollectItemsAt(depth - 1, row, items);
  });
}

static std::optional<PatternParts> ElementParts(const Expr* target,
                                                const Expr* source, size_t dims,
                                                SimContext& ctx, Arena& arena) {
  std::vector<Expr*> items;
  if (!CollectItemsAt(dims, target, items)) return std::nullopt;
  CallResultReceiverScope receiver(source, ctx, arena);
  std::vector<Logic4Vec> elements;
  if (dims == 1 || !CollectRowsOfQueues(source, ctx, arena, elements))
    CollectArrayOperand(source, ctx, arena, elements);
  PatternParts parts;
  if (!OneForEachItem(source, items.size(), elements.size(), ctx)) return parts;
  parts.reserve(items.size());
  for (size_t i = 0; i < items.size(); ++i) {
    parts.push_back(
        {.item = items[i], .value = OwnRhsWords(elements[i], arena)});
  }
  return parts;
}

static std::optional<PatternParts> PartsOfTarget(Expr* lhs, Expr* rhs,
                                                 SimContext& ctx,
                                                 Arena& arena) {
  const Expr* target = PositionalPattern(lhs);
  if (target == nullptr) return std::nullopt;
  Expr* source = rhs;
  if (rhs->kind == ExprKind::kAssignmentPattern) {
    if (!HoldsKeys(rhs)) return ItemParts(target, rhs, ctx, arena);
    source = TypedByTarget(lhs, rhs, ctx, arena);
  }
  const ArrayOperand kArray = ArrayOperandOf(source, ctx);
  if (kArray.dims > 0 && !kArray.is_assoc)
    return ElementParts(target, source, kArray.dims, ctx, arena);
  if (source == rhs) return std::nullopt;
  PatternParts whole;
  whole.push_back(
      {.item = lhs, .value = OwnRhsWords(EvalExpr(source, ctx, arena), arena)});
  return whole;
}

bool WritePatternTarget(const Stmt* stmt, SimContext& ctx, Arena& arena,
                        const PatternPartWriter& write) {
  if (stmt->rhs == nullptr) return false;
  std::optional<LhsIndexPin> pin;
  if (stmt->rhs->kind == ExprKind::kAssignmentPattern &&
      PositionalPattern(stmt->lhs) != nullptr)
    pin.emplace(stmt->lhs, ctx, arena);
  const std::optional<PatternParts> kParts =
      PartsOfTarget(stmt->lhs, stmt->rhs, ctx, arena);
  if (!kParts) return false;
  for (const PatternTargetPart& part : *kParts) write(part);
  return true;
}

}  // namespace delta
