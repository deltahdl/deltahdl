#include "simulator/eval_select_assoc.h"

#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {

void TakeElementType(const AssocArrayObject& aa, Logic4Vec& val) {
  if (aa.element_kind == ElementKind::kString && !aa.elements_are_queues &&
      aa.element_assoc == nullptr)
    val.is_string = true;
  if (val.is_string || val.is_real || !aa.elem_class.empty()) return;
  val.is_signed = aa.is_signed;
}

static Logic4Vec AssocDefault(const AssocArrayObject* aa, const Expr* select,
                              SimContext& ctx, Arena& arena) {
  if (aa->has_default) return aa->default_value;
  return NonexistentElementOf(select, aa->is_4state, aa->elem_width, ctx,
                              arena);
}

static void WarnAssocMiss(const AssocArrayObject* aa, std::string_view name,
                          SimContext& ctx, SourceLoc loc) {
  if (!aa->has_default)
    ctx.GetDiag().Warning(loc,
                          "associative array '" + std::string(name) +
                              "': read of non-existent index",
                          Subclause("7.8.6"));
}

void WarnUnknownAssocIndex(const AssocArrayObject& aa, const Expr* select,
                           std::string_view name, SimContext& ctx) {
  if (aa.has_default) return;
  ctx.GetDiag().Warning(
      select->index->range.start,
      "associative array '" + std::string(name) + "': index contains x/z",
      Subclause("7.8.6"));
}

static Logic4Vec AssocReadStr(const AssocArrayObject* aa,
                              const AssocElementRead& read, SimContext& ctx,
                              Arena& arena) {
  auto it = aa->str_data.find(AssocStringKey(read.key));
  if (it != aa->str_data.end()) return it->second;
  WarnAssocMiss(aa, read.name, ctx, read.select->index->range.start);
  return AssocDefault(aa, read.select, ctx, arena);
}

static Logic4Vec AssocReadInt(const AssocArrayObject* aa,
                              const AssocElementRead& read, SimContext& ctx,
                              Arena& arena) {
  if (HasUnknownBits(read.key)) {
    WarnUnknownAssocIndex(*aa, read.select, read.name, ctx);
    return AssocDefault(aa, read.select, ctx, arena);
  }
  auto it = aa->int_data.find(AssocIntKey(
      read.key, aa->is_wildcard, aa->index_width, aa->is_index_signed));
  if (it != aa->int_data.end()) return it->second;
  WarnAssocMiss(aa, read.name, ctx, read.select->index->range.start);
  return AssocDefault(aa, read.select, ctx, arena);
}

std::string_view AssocReportName(const Expr* base) {
  while (base->kind == ExprKind::kSelect) base = base->base;
  if (base->kind == ExprKind::kIdentifier) return NameAsWritten(*base);
  return base->rhs != nullptr ? base->rhs->text : std::string_view{};
}

Logic4Vec ReadAssocElement(const AssocArrayObject& aa,
                           const AssocElementRead& read, SimContext& ctx,
                           Arena& arena) {
  Logic4Vec out = aa.is_string_key ? AssocReadStr(&aa, read, ctx, arena)
                                   : AssocReadInt(&aa, read, ctx, arena);
  TakeElementType(aa, out);
  return out;
}

bool TryAssocSelect(const Expr* expr, SimContext& ctx, Arena& arena,
                    Logic4Vec& out) {
  if (expr->index_end) return false;
  auto* aa = FindAssocArrayOfBase(expr->base, ctx, arena);
  if (!aa) return false;
  const AssocElementRead kRead{expr, EvalExpr(expr->index, ctx, arena),
                               AssocReportName(expr->base)};
  out = ReadAssocElement(*aa, kRead, ctx, arena);
  return true;
}

}  // namespace delta
