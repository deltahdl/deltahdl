#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_element_shape.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/evaluation.h"
#include "simulator/gen_block_const_frame.h"
#include "simulator/lowerer.h"
#include "simulator/lowerer_register.h"
#include "simulator/pattern_type_key.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

static void RecordAssocElemInit(std::string_view name, const RtlirVariable& var,
                                AssocArrayObject* aa, SimContext& ctx,
                                Arena& arena) {
  if (!var.dtype || var.dtype->struct_members.empty()) return;
  if (var.dtype->kind == DataTypeKind::kUnion) return;
  bool any_init = false;
  for (const auto& m : var.dtype->struct_members) {
    if (m.init_expr) any_init = true;
  }
  if (!any_init) return;
  auto* elem = ctx.FindVariable(name);
  aa->has_elem_init = true;
  aa->elem_init = OwnRhsWords(elem->value, arena);
}

static std::vector<FixedDimShape> InnerDimsOf(const RtlirElementShape& shape) {
  std::vector<FixedDimShape> dims;
  dims.reserve(shape.inner_array_dims.size());
  for (const RtlirFixedDim& dim : shape.inner_array_dims)
    dims.push_back(FixedDimShape{dim.size, dim.lo, dim.descending});
  return dims;
}

static const PatternKeySubject* ElementArraySubject(const RtlirVariable& var,
                                                    SimContext& ctx,
                                                    Arena& arena) {
  if (var.element.array_size == 0) return nullptr;
  return arena.Create<PatternKeySubject>(
      SubjectOfVariableElement(var, ctx, arena));
}

static void ApplyElementShape(QueueObject* q,
                              const RtlirElementShape& element) {
  q->nested_queue_levels = element.nested_queue_levels;
  q->element_array_size = element.array_size;
  q->element_array_lo = element.array_lo;
  q->element_array_descending = element.array_descending;
  q->element_inner_dims = InnerDimsOf(element);
}

static uint32_t FixedElementCount(const ArrayInfo& info) {
  if (info.dim_sizes.empty()) return info.size;
  uint32_t count = 1;
  for (uint32_t size : info.dim_sizes) count *= size;
  return count;
}

static uint32_t StoredElementWidth(const RtlirVariable& var) {
  return var.is_event ? kEventMemberHandleWidth : var.width;
}

void CreateFixedElementQueues(std::string_view name, const RtlirVariable& var,
                              ElementKind kind, SimContext& ctx, Arena& arena) {
  ArrayInfo* info = ctx.FindArrayInfo(name);
  if (info == nullptr) return;
  info->elements_are_queues = true;
  info->element_dims =
      var.element.nested_queue_levels + (var.element.array_size > 0 ? 2 : 1);
  const uint32_t kCount = FixedElementCount(*info);
  for (uint32_t i = 0; i < kCount; ++i) {
    auto* key = arena.Create<std::string>(std::string(name) +
                                          ArrayElementSuffixAt(*info, i));
    QueueObject* q =
        ctx.CreateQueue(*key, StoredElementWidth(var), -1, var.is_4state);
    q->is_signed = var.is_signed;
    q->holds_events = var.is_event;
    ShapePackedElements(PackedTypeOf(var, ctx), q, ctx, arena);
    q->element_kind = kind;
    q->holds_class_handles = !var.class_type_name.empty();
    q->dynamic_levels = var.element.dynamic_levels;
    if (var.element.array_size > 0) {
      q->elements_are_queues = true;
      ApplyElementShape(q, var.element);
      q->element_subject = ElementArraySubject(var, ctx, arena);
      continue;
    }
    q->elements_are_queues = var.element.nested_queue_levels > 0;
    q->nested_queue_levels = var.element.nested_queue_levels > 0
                                 ? var.element.nested_queue_levels - 1
                                 : 0;
  }
}

static const AssocArrayObject* ElementAssocTemplate(
    const AssocArrayObject* outer, const RtlirAssocIndex& index, Arena& arena) {
  auto* inner = arena.Create<AssocArrayObject>();
  ShareAssocElementType(inner, *outer);
  inner->is_string_key = index.is_string;
  inner->is_wildcard = index.is_wildcard;
  inner->is_index_signed = index.is_signed;
  inner->index_width = index.width;
  inner->index_class = index.class_name;
  inner->index_type_name = index.type_name;
  return inner;
}

void ShapeQueueElements(QueueObject* q, const RtlirVariable& var,
                        SimContext& ctx, Arena& arena) {
  ShapePackedElements(PackedTypeOf(var, ctx), q, ctx, arena);
  q->elements_are_queues = var.elements_are_queues;
  ApplyElementShape(q, var.element);
  q->dynamic_levels =
      (q->dynamic_levels & 1U) | (var.element.dynamic_levels << 1U);
  q->element_subject = ElementArraySubject(var, ctx, arena);
}

void ShapeAssocElements(AssocArrayObject* aa, const RtlirVariable& var,
                        SimContext& ctx, Arena& arena) {
  ShapePackedElements(PackedTypeOf(var, ctx), aa, ctx, arena);
  aa->element_subject = ElementArraySubject(var, ctx, arena);
  aa->elements_are_queues = var.elements_are_queues;
  aa->nested_queue_levels = var.element.nested_queue_levels;
  aa->element_dynamic_levels = var.element.dynamic_levels;
  aa->element_array_size = var.element.array_size;
  aa->element_array_lo = var.element.array_lo;
  aa->element_array_descending = var.element.array_descending;
  aa->element_inner_dims = InnerDimsOf(var.element);
  if (var.element.assoc_index) {
    aa->element_assoc =
        ElementAssocTemplate(aa, *var.element.assoc_index, arena);
  }
  aa->element_queue_handles =
      var.elements_are_queues && !var.class_type_name.empty();
}

static DataTypeKind ElementTypeOf(const RtlirVariable& var,
                                  const SimContext& ctx) {
  if (var.is_real) return DataTypeKind::kReal;
  if (var.is_string) return DataTypeKind::kString;
  return AssocElementKindOf(
      var.dtype != nullptr ? *var.dtype : *var.written_type, ctx);
}

static ElementKind ElementKindOf(std::string_view name,
                                 const RtlirVariable& var,
                                 const SimContext& ctx) {
  return StoredKindOf(ElementTypeOf(var, ctx), ctx.GetVariableStructType(name));
}

static void InitFixedArrayFromConcat(std::string_view name,
                                     const RtlirVariable& var, SimContext& ctx,
                                     Arena& arena) {
  const Expr* init = var.init_expr;
  if (var.unpacked_size == 0 || init == nullptr ||
      (init->kind != ExprKind::kConcatenation &&
       init->kind != ExprKind::kStreamingConcat &&
       !IsArrayBitStreamCast(init))) {
    return;
  }
  GenBlockConstFrame loop_consts(var.gen_block_consts, ctx, arena);
  const ArrayInfo& info = *ctx.FindArrayInfo(name);
  if (init->kind != ExprKind::kConcatenation) {
    const std::string kPrefix(name);
    StreamIntoFixedArray({.prefix = kPrefix,
                          .info = info,
                          .fit = BitStreamFitOf(init, init->range.start)},
                         BitStreamSource(init, ctx, arena), ctx, arena);
    return;
  }
  DistributeConcatToArray(name, info, init, ctx, arena);
}

static void FillElementQueuesFromInit(std::string_view name,
                                      const RtlirVariable& var, SimContext& ctx,
                                      Arena& arena) {
  const Expr* init = var.init_expr;
  if (!var.elements_are_queues || init == nullptr ||
      init->kind != ExprKind::kAssignmentPattern)
    return;
  const ArrayInfo* info = ctx.FindArrayInfo(name);
  if (info == nullptr) return;
  GenBlockConstFrame loop_consts(var.gen_block_consts, ctx, arena);
  DistributePatternToArray(name, *info, init, ctx, arena);
}

static bool ElementsTakeInit(const RtlirVariable& var) {
  const Expr* init = var.init_expr;
  return init != nullptr && !var.elements_are_queues &&
         init->kind != ExprKind::kConcatenation &&
         init->kind != ExprKind::kStreamingConcat;
}

void Lowerer::LowerVarAggregate(std::string_view name, const RtlirVariable& var,
                                bool init_waits) {
  if (!init_waits) {
    CreateVarAggregate(name, var);
    return;
  }
  RtlirVariable shape = var;
  shape.init_expr = nullptr;
  CreateVarAggregate(name, shape);
}

void Lowerer::InitVarAggregate(std::string_view name,
                               const RtlirVariable& var) {
  if (var.is_queue || var.is_dynamic) {
    LowerDynArrayInit(ctx_.FindQueue(name), var);
  } else if (var.is_assoc) {
    AssocArrayObject* aa = ctx_.FindAssocArray(name);
    LowerAssocArrayInit(aa, var);
    RecordAssocElemInit(name, var, aa, ctx_, arena_);
  } else {
    if (ElementsTakeInit(var)) InitArrayElements(name, var, ctx_, arena_);
    InitFixedArrayFromConcat(name, var, ctx_, arena_);
    FillElementQueuesFromInit(name, var, ctx_, arena_);
  }
}

void Lowerer::CreateVarAggregate(std::string_view name,
                                 const RtlirVariable& var) {
  if (var.is_queue) {
    auto* q = ctx_.CreateQueue(name, StoredElementWidth(var),
                               var.queue_max_size, var.is_4state);
    q->is_signed = var.is_signed;
    q->elem_type_kind = var.elem_type_kind;
    q->holds_events = var.is_event;
    q->holds_class_handles = !var.class_type_name.empty();
    q->element_kind = ElementKindOf(name, var, ctx_);
    ShapeQueueElements(q, var, ctx_, arena_);
    LowerDynArrayInit(q, var);
  } else if (var.is_dynamic) {
    auto* q =
        ctx_.CreateQueue(name, StoredElementWidth(var), -1, var.is_4state);
    q->holds_events = var.is_event;
    q->dynamic_levels = 1;
    q->is_signed = var.is_signed;
    q->elem_type_kind = var.elem_type_kind;
    q->element_kind = ElementKindOf(name, var, ctx_);
    ShapeQueueElements(q, var, ctx_, arena_);
    LowerDynArrayInit(q, var);

    ArrayInfo info;
    info.is_dynamic = true;
    info.elem_width = q->elem_width;
    info.is_4state = var.is_4state;
    ctx_.RegisterArray(name, info);
  } else if (var.is_assoc) {
    auto* aa = ctx_.CreateAssocArray(
        name, var.width, var.is_string_index,
        AssocArraySpec{var.assoc_index_width, var.is_wildcard_index,
                       var.is_4state, var.is_index_signed,
                       var.assoc_index_class_name, var.assoc_index_type_name});
    aa->is_signed = var.is_signed;
    RecordAssocElementType(aa, ElementTypeOf(var, ctx_),
                           ctx_.GetVariableStructType(name));
    ShapeAssocElements(aa, var, ctx_, arena_);
    LowerAssocArrayInit(aa, var);
    RecordAssocElemInit(name, var, aa, ctx_, arena_);
  } else {
    {
      GenBlockConstFrame loop_consts(var.gen_block_consts, ctx_, arena_);
      RtlirVariable shape = var;
      if (!ElementsTakeInit(var)) shape.init_expr = nullptr;
      CreateArrayElements(name, shape, ctx_, arena_);
    }
    if (var.elements_are_queues)
      CreateFixedElementQueues(name, var, ElementKindOf(name, var, ctx_), ctx_,
                               arena_);
    InitFixedArrayFromConcat(name, var, ctx_, arena_);
    FillElementQueuesFromInit(name, var, ctx_, arena_);
  }
}

}  // namespace delta
