#include "simulator/pattern_target.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <iterator>
#include <optional>
#include <span>
#include <string>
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
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

using PatternParts = std::vector<PatternTargetPart>;

static std::optional<PatternParts> PartsOfTarget(Expr* lhs, Expr* rhs,
                                                 SimContext& ctx, Arena& arena);

static const Expr* PositionalPattern(const Expr* expr) {
  const Expr* pattern = UnwrapTypedPattern(expr);
  return pattern->kind == ExprKind::kAssignmentPattern ? pattern : nullptr;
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

static bool TakesAnArray(const Expr* target, SimContext& ctx) {
  if (const Expr* pattern = PositionalPattern(target)) {
    return std::ranges::any_of(pattern->elements, [&ctx](const Expr* item) {
      return TakesAnArray(item, ctx);
    });
  }
  return !FixedBoundsOf(target, ctx).empty();
}

static Expr* ElementAt(Expr* array, int64_t index, Arena& arena) {
  const auto kBits = static_cast<uint32_t>(index);
  auto* literal = arena.Create<Expr>();
  literal->kind = ExprKind::kIntegerLiteral;
  literal->range = array->range;
  literal->text = *arena.Create<std::string>(std::format("32'sh{:x}", kBits));
  literal->int_val = kBits;
  auto* element = arena.Create<Expr>();
  element->kind = ExprKind::kSelect;
  element->range = array->range;
  element->base = array;
  element->index = literal;
  return element;
}

static Expr* PatternOfElements(Expr* array,
                               std::span<const FixedDimShape> bounds,
                               Arena& arena) {
  if (bounds.empty()) return array;
  const FixedDimShape& outer = bounds.front();
  auto* pattern = arena.Create<Expr>();
  pattern->kind = ExprKind::kAssignmentPattern;
  pattern->range = array->range;
  pattern->elements.reserve(outer.size);
  for (uint32_t i = 0; i < outer.size; ++i) {
    const uint32_t kStep = outer.descending ? outer.size - 1 - i : i;
    pattern->elements.push_back(PatternOfElements(
        ElementAt(array, outer.lo + kStep, arena), bounds.subspan(1), arena));
  }
  return pattern;
}

static Expr* ElementsOfArray(Expr* item, SimContext& ctx, Arena& arena) {
  std::vector<FixedDimShape> bounds = FixedBoundsOf(item, ctx);
  if (bounds.empty() || item->index_end == nullptr)
    return PatternOfElements(item, bounds, arena);
  const auto [kLow, kCount] = SelectRange(item, ctx, arena);
  bounds.front().lo = kLow;
  bounds.front().size = kCount;
  return PatternOfElements(item->base, bounds, arena);
}

static Expr* SpreadArrays(Expr* target, SimContext& ctx, Arena& arena) {
  const Expr* pattern = PositionalPattern(target);
  if (pattern == nullptr) return ElementsOfArray(target, ctx, arena);
  auto* spread = arena.Create<Expr>(*pattern);
  for (Expr*& item : spread->elements) item = SpreadArrays(item, ctx, arena);
  return pattern == target ? spread : TypedByTarget(target, spread, ctx, arena);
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

static PatternParts WholePart(Expr* item, const Logic4Vec& value) {
  PatternParts whole;
  whole.push_back({.item = item, .value = value});
  return whole;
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

static void CollectItemsAt(size_t depth, Expr* target,
                           std::vector<Expr*>& items) {
  const Expr* pattern = depth > 0 ? PositionalPattern(target) : nullptr;
  if (pattern == nullptr) {
    items.push_back(target);
    return;
  }
  for (Expr* item : pattern->elements) CollectItemsAt(depth - 1, item, items);
}

static PatternParts ElementParts(Expr* target, const Expr* source, size_t dims,
                                 SimContext& ctx, Arena& arena) {
  std::vector<Expr*> items;
  CollectItemsAt(dims, target, items);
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
    return ElementParts(lhs, source, kArray.dims, ctx, arena);
  if (source == rhs) return std::nullopt;
  return WholePart(lhs, OwnRhsWords(EvalExpr(source, ctx, arena), arena));
}

bool WritePatternTarget(const Stmt* stmt, SimContext& ctx, Arena& arena,
                        const PatternPartWriter& write) {
  if (PositionalPattern(stmt->lhs) == nullptr) return false;
  const bool kTakesAnArray = TakesAnArray(stmt->lhs, ctx);
  std::optional<LhsIndexPin> pin;
  if (kTakesAnArray || stmt->rhs->kind == ExprKind::kAssignmentPattern)
    pin.emplace(stmt->lhs, ctx, arena);
  Expr* target =
      kTakesAnArray ? SpreadArrays(stmt->lhs, ctx, arena) : stmt->lhs;
  std::optional<PatternParts> parts =
      PartsOfTarget(target, stmt->rhs, ctx, arena);
  if (!parts && !kTakesAnArray) return false;
  if (!parts)
    parts = WholePart(target, ValueForItem(target, stmt->rhs, ctx, arena));
  for (const PatternTargetPart& part : *parts) write(part);
  return true;
}

}  // namespace delta
