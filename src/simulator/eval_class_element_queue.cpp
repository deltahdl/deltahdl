#include "simulator/eval_class_element_queue.h"

#include <cstdint>
#include <string>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/class_object.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {

QueueObject* ClassElementQueueNamed(const ClassArrayRef& ref,
                                    const std::string& key, Arena& arena) {
  auto& slots = ref.static_owner != nullptr
                    ? ref.static_owner->static_queue_properties
                    : ref.obj->queue_properties;
  QueueObject*& slot = slots[key];
  if (slot == nullptr)
    slot = arena.Create<QueueObject>(*ref.prop->element_queue);
  return slot;
}

ClassArrayRef ClassElementQueueRoot(ClassObject* obj,
                                    const ClassTypeInfo* level,
                                    const ClassTypeInfo::PropertyInfo& prop) {
  const bool kMulti = prop.dim_sizes.size() >= 2;
  ClassArrayRef root{.obj = obj,
                     .prop = &prop,
                     .bare = false,
                     .size = kMulti ? prop.dim_sizes[0] : prop.array_size,
                     .lo = kMulti ? prop.dim_los[0] : prop.array_lo,
                     .static_owner = obj == nullptr ? level : nullptr,
                     .level = level,
                     .path = {},
                     .scope_size = 0,
                     .dim = 0};
  NameHiddenArray(root);
  return root;
}

QueueObject* ClassElementQueue(const ClassArrayRef& ref, int64_t index,
                               Arena& arena) {
  if (index < ref.lo || index >= ref.lo + static_cast<int64_t>(ref.size))
    return nullptr;
  return ClassElementQueueNamed(ref, ClassArrayRefElementKey(ref, index),
                                arena);
}

bool ClassElementQueueArray(const Expr* e, SimContext& ctx, Arena& arena,
                            ClassArrayRef& out) {
  return ResolveClassArray(e, ctx, arena, out) &&
         out.prop->element_queue != nullptr;
}

QueueObject* ClassPropertyElementQueue(const Expr* sel, SimContext& ctx,
                                       Arena& arena) {
  ClassArrayRef ref;
  if (!ClassElementQueueArray(sel->base, ctx, arena, ref) ||
      ClassArrayHoldsSubarrays(ref))
    return nullptr;
  Logic4Vec idx = EvalExpr(sel->index, ctx, arena);
  if (HasUnknownBits(idx)) return nullptr;
  return ClassElementQueue(ref, static_cast<int64_t>(idx.ToUint64()), arena);
}

std::string ClassElementQueuePrefix(const ClassArrayRef& ref) {
  return ref.path.empty() ? std::string(ref.prop->name) : ref.path;
}

ArrayInfo ClassElementQueueInfo(const ClassArrayRef& ref) {
  const ClassTypeInfo::PropertyInfo& prop = *ref.prop;
  ArrayInfo info;
  info.elements_are_queues = true;
  info.lo = static_cast<uint32_t>(ref.lo);
  info.size = ref.size;
  if (prop.dim_sizes.size() < 2) {
    info.is_descending = prop.array_descending;
    return info;
  }
  info.is_descending = prop.dim_descending[ref.dim];
  if (ref.dim + 1 == prop.dim_sizes.size()) return info;
  info.dim_los.assign(prop.dim_los.begin() + ref.dim, prop.dim_los.end());
  info.dim_sizes.assign(prop.dim_sizes.begin() + ref.dim, prop.dim_sizes.end());
  info.dim_descending.assign(prop.dim_descending.begin() + ref.dim,
                             prop.dim_descending.end());
  return info;
}

std::vector<QueueObject*> ClassElementQueues(const ClassArrayRef& ref,
                                             const ArrayInfo& info,
                                             Arena& arena) {
  const std::string kPrefix = ClassElementQueuePrefix(ref);
  std::vector<QueueObject*> out;
  const uint32_t kCount = ArrayElementCount(info);
  out.reserve(kCount);
  for (uint32_t k = 0; k < kCount; ++k) {
    out.push_back(ClassElementQueueNamed(
        ref, kPrefix + ArrayElementSuffixAt(info, k), arena));
  }
  return out;
}

}  // namespace delta
