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
#include "simulator/eval_array_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/variable.h"

namespace delta {

bool HasSubarrayElements(const ArrayInfo& info) {
  return info.dim_sizes.size() >= 2;
}

template <typename T>
static std::vector<T> AfterFirst(const std::vector<T>& v) {
  auto skip = static_cast<std::ptrdiff_t>(std::min<size_t>(1, v.size()));
  return std::vector<T>(v.begin() + skip, v.end());
}

static ArrayInfo SubarrayInfo(const ArrayInfo& info) {
  ArrayInfo sub;
  sub.lo = info.dim_los[1];
  sub.size = info.dim_sizes[1];
  sub.is_descending = info.dim_descending[1];
  sub.elem_width = info.elem_width;
  sub.is_4state = info.is_4state;
  sub.elem_type_kind = info.elem_type_kind;
  sub.elem_type_name = info.elem_type_name;
  sub.elem_is_signed = info.elem_is_signed;
  sub.elem_range = info.elem_range;
  sub.elements_are_queues = info.elements_are_queues;
  sub.element_dims = info.element_dims;
  if (info.dim_sizes.size() > 2) {
    sub.dim_los = AfterFirst(info.dim_los);
    sub.dim_sizes = AfterFirst(info.dim_sizes);
    sub.dim_descending = AfterFirst(info.dim_descending);
  }
  return sub;
}

struct LeafBinding {
  const ArrayInfo& sub;
  SimContext& ctx;
  Arena& arena;
};

void BindElementIterator(std::string_view iter_name, const Logic4Vec& elem,
                         SimContext& ctx) {
  Variable* item =
      ctx.CreateLocalVariable(iter_name, elem.width, elem.is_signed);
  item->value = elem;
  item->is_string = elem.is_string;
  item->is_real = elem.is_real;
}

static void BindSubarrayLeaves(const LeafBinding& lb, const std::string& src,
                               const std::string& dst, size_t dim) {
  const ArrayInfo& sub = lb.sub;
  bool is_multi = !sub.dim_sizes.empty();
  uint32_t lo = is_multi ? sub.dim_los[dim] : sub.lo;
  uint32_t size = is_multi ? sub.dim_sizes[dim] : sub.size;
  if (is_multi && dim + 1 < sub.dim_sizes.size()) {
    for (uint32_t j = 0; j < size; ++j) {
      std::string index = "[" + std::to_string(lo + j) + "]";
      BindSubarrayLeaves(lb, src + index, dst + index, dim + 1);
    }
    return;
  }
  ArrayInfo row;
  row.lo = lo;
  row.size = size;
  row.elem_width = sub.elem_width;
  row.is_4state = sub.is_4state;
  std::vector<Logic4Vec> leaves =
      CollectVecElements(src, row, lb.ctx, lb.arena);
  for (uint32_t j = 0; j < size; ++j) {
    auto* name =
        lb.arena.Create<std::string>(dst + "[" + std::to_string(lo + j) + "]");
    BindElementIterator(*name, leaves[j], lb.ctx);
  }
}

bool ResolveSubarraySelect(const Expr* sel, SimContext& ctx, Arena& arena,
                           std::string& prefix, ArrayInfo& sub) {
  std::vector<const Expr*> indices;
  const Expr* base = sel;
  while (base != nullptr && base->kind == ExprKind::kSelect &&
         base->index != nullptr && base->index_end == nullptr) {
    indices.insert(indices.begin(), base->index);
    base = base->base;
  }
  if (indices.empty()) return false;
  const std::string_view kRoot = base->kind == ExprKind::kIdentifier
                                     ? base->text
                                     : ArrayRootKey(base, arena);
  const ArrayInfo* info = ctx.FindArrayInfo(kRoot);
  if (info == nullptr || info->dim_sizes.size() <= indices.size()) return false;
  prefix = std::string(kRoot);
  ArrayInfo level = *info;
  for (const Expr* index : indices) {
    Logic4Vec value = EvalExpr(index, ctx, arena);
    uint32_t lo = level.dim_los[0];
    uint64_t at = value.ToUint64();
    if (HasUnknownBits(value) || at < lo || at >= lo + level.dim_sizes[0])
      return false;
    prefix += "[" + std::to_string(at) + "]";
    level = SubarrayInfo(level);
  }
  sub = std::move(level);
  return true;
}

void BindSubarrayIterator(const SubarrayElement& element,
                          std::string_view iter_name, SimContext& ctx,
                          Arena& arena) {
  ArrayInfo sub = SubarrayInfo(element.info);
  std::string src = std::string(element.array_name) + "[" +
                    std::to_string(element.info.dim_los[0] + element.offset) +
                    "]";
  BindSubarrayLeaves(LeafBinding{sub, ctx, arena}, src, std::string(iter_name),
                     0);
  ctx.RegisterArrayInScope(iter_name, sub);
}

}  // namespace delta
