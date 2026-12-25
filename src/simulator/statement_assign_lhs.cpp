#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_args_scoped.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_semaphore.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

void BuildLhsName(const Expr* expr, std::string& out) {
  if (expr->kind == ExprKind::kIdentifier) {
    AppendIdentifierScope(*expr, out);
    out += expr->text;
    return;
  }
  if (expr->kind == ExprKind::kSelect && expr->index_end == nullptr &&
      expr->index->kind == ExprKind::kIntegerLiteral) {
    BuildLhsName(expr->base, out);
    out += "[" + std::to_string(expr->index->int_val) + "]";
    return;
  }
  if (expr->kind == ExprKind::kMemberAccess) {
    BuildLhsName(expr->lhs, out);
    out += '.';
    BuildLhsName(expr->rhs, out);
  }
}

Variable* TryResolveArrayElement(const Expr* lhs, SimContext& ctx) {
  if (lhs->kind != ExprKind::kSelect) return nullptr;
  if (lhs->index_end || SelectsOwnProperty(lhs, ctx)) return nullptr;
  std::string_view key = ArrayRootKey(lhs->base, ctx.GetArena());
  if (key.empty()) return nullptr;
  auto idx = EvalExpr(lhs->index, ctx, ctx.GetArena());
  if (HasUnknownBits(idx)) return nullptr;
  auto elem_name =
      std::string(key) + "[" + std::to_string(idx.ToUint64()) + "]";
  return ctx.FindVariable(elem_name);
}

bool BuildCompoundLhsName(const Expr* expr, SimContext& ctx, Arena& arena,
                          std::string& name) {
  if (expr->kind == ExprKind::kIdentifier) {
    name = expr->text;
    return true;
  }
  if (expr->kind == ExprKind::kMemberAccess) {
    name = ArrayRootKey(expr, arena);
    return ctx.FindArrayInfo(name) != nullptr ||
           ctx.FindVariable(name) != nullptr;
  }
  if (expr->kind != ExprKind::kSelect || expr->index_end) return false;
  if (!BuildCompoundLhsName(expr->base, ctx, arena, name)) return false;
  auto idx_val = EvalExpr(expr->index, ctx, arena);
  if (HasUnknownBits(idx_val)) return false;
  name += "[" + std::to_string(idx_val.ToUint64()) + "]";
  return true;
}

std::string_view CompoundRootName(const Expr* e, Arena& arena) {
  while (e->kind == ExprKind::kSelect) e = e->base;
  return ArrayRootKey(e, arena);
}

static bool AnIndexIsOutOfRange(const Expr* lhs, const ArrayInfo& info,
                                SimContext& ctx, Arena& arena) {
  std::vector<const Expr*> selects;
  for (const Expr* p = lhs; p->kind == ExprKind::kSelect; p = p->base)
    selects.push_back(p);
  const bool kSeveral = !info.dim_sizes.empty();
  const size_t kIndices =
      std::min(selects.size(), kSeveral ? info.dim_sizes.size() : size_t{1});
  for (size_t d = 0; d < kIndices; ++d) {
    const Expr* select = selects[selects.size() - 1 - d];
    const uint64_t kAt = EvalExpr(select->index, ctx, arena).ToUint64();
    const uint64_t kLow = kSeveral ? info.dim_los[d] : info.lo;
    const uint64_t kCount = kSeveral ? info.dim_sizes[d] : info.size;
    if (kAt < kLow || kAt >= kLow + kCount) return true;
  }
  return false;
}

Variable* TryResolveCompoundElement(const Expr* lhs, SimContext& ctx,
                                    Arena& arena, bool* absent_element) {
  if (absent_element != nullptr) *absent_element = false;
  if (lhs->kind != ExprKind::kSelect || !lhs->base) return nullptr;
  if (lhs->base->kind != ExprKind::kSelect) return nullptr;
  if (lhs->index_end) return nullptr;
  std::string compound;
  if (!BuildCompoundLhsName(lhs, ctx, arena, compound)) return nullptr;
  if (auto* var = ctx.FindVariable(compound)) return var;
  const ArrayInfo* info = ctx.FindArrayInfo(CompoundRootName(lhs, arena));
  if (info != nullptr && AnIndexIsOutOfRange(lhs, *info, ctx, arena)) {
    if (absent_element != nullptr) *absent_element = true;
    return nullptr;
  }
  uint32_t width = info != nullptr ? info->elem_width : 32;
  auto& name = *arena.Create<std::string>(std::move(compound));
  return ctx.HasLocalScope() ? ctx.CreateLocalVariable(name, width)
                             : ctx.CreateVariable(name, width);
}

static Variable* VariableNamedBare(const Expr* name, SimContext& ctx) {
  if (StartsAtAClassMember(name, ctx)) return nullptr;
  return ctx.FindVariable(IdentifierLookupKey(name));
}

Variable* ResolveLhsVariable(const Expr* lhs, SimContext& ctx) {
  if (lhs->kind == ExprKind::kIdentifier) {
    return VariableNamedBare(lhs, ctx);
  }
  if (lhs->kind == ExprKind::kMemberAccess) {
    std::string name;
    BuildLhsName(lhs, name);
    if (StartsAtAClassMember(lhs, ctx)) return ctx.FindLocalVariable(name);
    std::string rooted = RootedReferenceKey(name);
    if (!rooted.empty()) {
      if (Variable* var = ctx.FindVariable(rooted)) return var;
    }
    auto resolved = StripRootPrefix(name);
    if (Variable* var = ctx.FindVariable(resolved)) return var;
    return FunctionStaticLocal(lhs, ctx, ctx.GetArena());
  }
  if (lhs->kind == ExprKind::kSelect && lhs->base) {
    return SelectsOwnProperty(lhs, ctx) ? nullptr
                                        : ResolveLhsVariable(lhs->base, ctx);
  }
  return nullptr;
}

}  // namespace delta
