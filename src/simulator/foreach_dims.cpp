#include "simulator/foreach_dims.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_element_queue.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

std::string GetForeachArrayName(const Expr* expr) {
  if (!expr) return {};
  if (expr->kind == ExprKind::kIdentifier) return std::string(expr->text);
  if (expr->kind == ExprKind::kMemberAccess) {
    std::string name;
    BuildLhsName(expr, name);
    return name;
  }
  return {};
}

static ForeachDim DimOfRange(std::string_view var, const PackedRange& range) {
  return {var, range.left, range.left > range.right,
          static_cast<uint64_t>(range.HighIndex() - range.LowIndex()) + 1};
}

static ForeachDim DimOfExtent(int64_t lo, uint64_t size, bool descending) {
  int64_t high = lo + static_cast<int64_t>(size) - 1;
  return {{}, descending ? high : lo, descending, size};
}

static void AppendUnpackedDims(const ArrayInfo& info,
                               std::vector<ForeachDim>& dims,
                               std::string& elem_key) {
  if (info.dim_sizes.empty()) {
    dims.push_back(DimOfExtent(info.lo, info.size, info.is_descending));
    elem_key += "[" + std::to_string(info.lo) + "]";
    return;
  }
  for (size_t k = 0; k < info.dim_sizes.size(); ++k) {
    bool descending = k < info.dim_descending.size() && info.dim_descending[k];
    dims.push_back(DimOfExtent(info.dim_los[k], info.dim_sizes[k], descending));
    elem_key += "[" + std::to_string(info.dim_los[k]) + "]";
  }
}

static void AppendPackedDims(const Variable& v, std::vector<ForeachDim>& dims) {
  dims.push_back(DimOfRange({}, v.DeclaredRange()));
  if (!v.has_packed_range) return;
  for (const auto& range : v.inner_packed_dims)
    dims.push_back(DimOfRange({}, range));
}

static std::vector<ForeachDim> NamedDims(const Stmt* stmt,
                                         const std::vector<ForeachDim>& all) {
  std::vector<ForeachDim> named;
  for (size_t k = 0; k < stmt->foreach_vars.size() && k < all.size(); ++k) {
    if (stmt->foreach_vars[k].empty()) continue;
    named.push_back(all[k]);
    named.back().var = stmt->foreach_vars[k];
  }
  return named;
}

uint32_t ForeachArraySize(std::string_view name, SimContext& ctx) {
  if (const ArrayInfo* info = ctx.FindArrayInfo(name)) return info->size;
  const Variable* var = ctx.FindVariable(name);
  if (var == nullptr) return 0;
  if (ctx.IsStringVariable(name)) return var->value.width / 8;
  return var->value.width;
}

std::vector<ForeachDim> DeclaredForeachDims(const Stmt* stmt, SimContext& ctx) {
  std::string name = GetForeachArrayName(stmt->expr);
  if (name.empty() || ctx.IsStringVariable(name)) return {};
  std::vector<ForeachDim> all;
  std::string elem_key = name;
  if (const ArrayInfo* info = ctx.FindArrayInfo(name)) {
    if (info->is_dynamic || info->is_queue) return {};
    AppendUnpackedDims(*info, all, elem_key);
    if (info->elements_are_queues) return NamedDims(stmt, all);
  }
  const Variable* elem = ctx.FindVariable(elem_key);
  if (elem != nullptr && !elem->is_string) {
    AppendPackedDims(*elem, all);
  } else if (all.empty()) {
    return {};
  }
  return NamedDims(stmt, all);
}

std::vector<ForeachDim> ClassArrayForeachDims(const Stmt* stmt,
                                              const ClassArrayRef& ref) {
  if (ref.dim != 0) return {};
  std::vector<ForeachDim> all;
  if (!ClassArrayHoldsSubarrays(ref)) {
    all.push_back(DimOfExtent(ref.lo, ref.size, ref.prop->array_descending));
    return NamedDims(stmt, all);
  }
  const auto& prop = *ref.prop;
  for (size_t k = 0; k < prop.dim_sizes.size(); ++k) {
    bool descending = k < prop.dim_descending.size() && prop.dim_descending[k];
    all.push_back(DimOfExtent(prop.dim_los[k], prop.dim_sizes[k], descending));
  }
  return NamedDims(stmt, all);
}

std::vector<ForeachDim> StructMemberForeachDims(const Stmt* stmt,
                                                const StructFieldInfo& member) {
  return NamedDims(
      stmt, {DimOfRange({}, PackedRange{member.elem_left, member.elem_right})});
}

uint64_t ForeachCombinationCount(const std::vector<ForeachDim>& dims) {
  uint64_t total = 1;
  for (const auto& d : dims) total *= d.size;
  return total;
}

std::vector<Variable*> CreateForeachDimVars(const std::vector<ForeachDim>& dims,
                                            SimContext& ctx) {
  std::vector<Variable*> vars;
  vars.reserve(dims.size());
  for (const auto& d : dims) {
    vars.push_back(ctx.CreateLocalVariable(d.var, 32, true));
  }
  return vars;
}

void SetForeachDimVars(const std::vector<ForeachDim>& dims,
                       const std::vector<Variable*>& vars, uint64_t n,
                       Arena& arena) {
  for (size_t k = dims.size(); k-- > 0;) {
    uint64_t pos = n % dims[k].size;
    n /= dims[k].size;
    vars[k]->value = MakeLogic4VecVal(
        arena, 32, static_cast<uint64_t>(dims[k].IndexAt(pos)));
    vars[k]->value.is_signed = true;
  }
}

ForeachElementDim ForeachElementDimOf(const Stmt* stmt,
                                      const AssocArrayObject* aa,
                                      SimContext& ctx, Arena& arena) {
  ForeachElementDim dim;
  if (stmt->foreach_vars.size() < 2 || stmt->foreach_vars[1].empty())
    return dim;
  if (aa != nullptr) {
    if (!aa->elements_are_queues) return dim;
    dim.assoc = aa;
  } else {
    const QueueObject* q = FindQueueOfBase(stmt->expr, ctx, arena);
    if (q == nullptr || !q->elements_are_queues) return dim;
    dim.queue = q;
  }
  dim.var = ctx.CreateLocalVariable(stmt->foreach_vars[1], 32, true);
  return dim;
}

const QueueObject* ForeachElementQueue(const ForeachElementDim& dim,
                                       const std::vector<Logic4Vec>& keys,
                                       uint32_t i, Arena& arena) {
  if (dim.assoc != nullptr)
    return AssocElementQueueAt(*dim.assoc, keys[i], arena);
  return ElementQueueOrDefault(*dim.queue, i, arena);
}

static size_t FixedDimsOfElementQueueArray(const Stmt* stmt, SimContext& ctx,
                                           ForeachElementLevels& levels) {
  std::string name = GetForeachArrayName(stmt->expr);
  const ArrayInfo* info = name.empty() ? nullptr : ctx.FindArrayInfo(name);
  if (info != nullptr) {
    if (info->is_dynamic || info->is_queue || !info->elements_are_queues)
      return 0;
    levels.prefix = std::move(name);
    return std::max<size_t>(info->dim_sizes.size(), 1);
  }
  ClassArrayRef ref;
  if (!ClassElementQueueArray(stmt->expr, ctx, ctx.GetArena(), ref) ||
      ref.dim != 0)
    return 0;
  levels.prefix = ClassElementQueuePrefix(ref);
  levels.class_ref = ref;
  return std::max<size_t>(ref.prop->dim_sizes.size(), 1);
}

ForeachElementLevels ForeachElementLevelsOf(const Stmt* stmt, SimContext& ctx) {
  ForeachElementLevels found;
  const size_t kFixed = FixedDimsOfElementQueueArray(stmt, ctx, found);
  ForeachElementLevels levels;
  if (kFixed == 0) return levels;
  const std::vector<std::string_view>& vars = stmt->foreach_vars;
  if (vars.size() <= kFixed) return levels;
  for (size_t k = 0; k < kFixed; ++k) {
    if (vars[k].empty()) return levels;
  }
  for (size_t k = kFixed; k < vars.size() && !vars[k].empty(); ++k)
    levels.vars.push_back(vars[k]);
  levels.prefix = std::move(found.prefix);
  levels.class_ref = std::move(found.class_ref);
  return levels;
}

std::vector<Variable*> CreateForeachElementVars(
    const ForeachElementLevels& levels, SimContext& ctx) {
  std::vector<Variable*> vars;
  vars.reserve(levels.vars.size());
  for (std::string_view var : levels.vars)
    vars.push_back(ctx.CreateLocalVariable(var, 32, true));
  return vars;
}

const QueueObject* ForeachFixedElementQueue(const ForeachElementLevels& levels,
                                            const std::vector<Variable*>& fixed,
                                            SimContext& ctx) {
  std::string key = levels.prefix;
  for (const Variable* var : fixed)
    key += "[" + std::to_string(var->value.ToUint64()) + "]";
  if (levels.class_ref)
    return ClassElementQueueNamed(*levels.class_ref, key, ctx.GetArena());
  return ctx.FindQueue(key);
}

const QueueObject* ForeachInnerElementQueue(const QueueObject& element,
                                            uint32_t p, Arena& arena) {
  return element.elements_are_queues ? ElementQueueOrDefault(element, p, arena)
                                     : nullptr;
}

Logic4Vec ForeachElementIndex(const QueueObject& element, uint32_t p,
                              Arena& arena) {
  auto size = static_cast<int64_t>(element.elements.size());
  int64_t index = element.index_descending ? element.index_lo + size - 1 - p
                                           : element.index_lo + p;
  Logic4Vec value = MakeLogic4VecVal(arena, 32, static_cast<uint64_t>(index));
  value.is_signed = true;
  return value;
}

}  // namespace delta
