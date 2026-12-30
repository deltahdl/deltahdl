#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_eval.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/block_enums.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/declared_class_key.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_function_args_scoped.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/instance_prefix_override.h"
#include "simulator/lowerer_register.h"
#include "simulator/pattern_type_key.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/static_aggregate.h"
#include "simulator/variable.h"
#include "simulator/virtual_interface.h"

namespace delta {

uint32_t ElementIndexAt(const ArrayInfo& info, uint32_t k) {
  return info.is_descending ? info.lo + info.size - 1 - k : info.lo + k;
}

uint32_t ArrayElementCount(const ArrayInfo& info) {
  if (info.dim_sizes.empty()) return info.size;
  uint32_t count = 1;
  for (uint32_t size : info.dim_sizes) count *= size;
  return count;
}

std::string ArrayElementSuffixAt(const ArrayInfo& info, uint32_t k) {
  if (info.dim_sizes.empty()) {
    return "[" + std::to_string(ElementIndexAt(info, k)) + "]";
  }
  std::string suffix;
  for (size_t d = info.dim_sizes.size(); d-- > 0;) {
    uint32_t size = info.dim_sizes[d];
    uint32_t pos = size == 0 ? 0 : k % size;
    if (size != 0) k /= size;
    uint32_t lo = d < info.dim_los.size() ? info.dim_los[d] : 0;
    bool descending = d < info.dim_descending.size() && info.dim_descending[d];
    uint32_t idx = descending ? lo + size - 1 - pos : lo + pos;
    suffix.insert(0, "[" + std::to_string(idx) + "]");
  }
  return suffix;
}

namespace {

struct FixedDim {
  uint32_t lo = 0;
  uint32_t size = 0;
  bool descending = false;
};

std::optional<FixedDim> FixedDimOf(const Expr* dim, SimContext& ctx,
                                   Arena& arena) {
  if (dim == nullptr || IsQueueDim(dim) || IsAssocIndexDim(dim, ctx))
    return std::nullopt;
  int64_t left = 0;
  int64_t right = 0;
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon) {
    left = SelectBoundValue(EvalExpr(dim->lhs, ctx, arena));
    right = SelectBoundValue(EvalExpr(dim->rhs, ctx, arena));
  } else {
    auto size = static_cast<int64_t>(EvalExpr(dim, ctx, arena).ToUint64());
    if (size <= 0) return std::nullopt;
    right = size - 1;
  }
  return FixedDim{static_cast<uint32_t>(std::min(left, right)),
                  static_cast<uint32_t>(std::abs(left - right) + 1),
                  left > right};
}

}  // namespace

static std::optional<ArrayInfo> FixedFormalShape(const FunctionArg& formal,
                                                 uint32_t elem_width,
                                                 SimContext& ctx,
                                                 Arena& arena) {
  if (formal.unpacked_dims.empty()) return std::nullopt;
  ArrayInfo info;
  info.elem_width = elem_width;
  info.elem_type_kind = formal.data_type.kind;
  info.elem_is_signed = DeclaredTypeIsSigned(formal.data_type, ctx);
  info.holds_virtual_interfaces =
      DeclaresAVirtualInterface(formal.data_type, ctx);
  bool multi = formal.unpacked_dims.size() > 1;
  for (const Expr* dim : formal.unpacked_dims) {
    auto fixed = FixedDimOf(dim, ctx, arena);
    if (!fixed) return std::nullopt;
    if (info.size == 0) {
      info.lo = fixed->lo;
      info.size = fixed->size;
      info.is_descending = fixed->descending;
    }
    if (!multi) continue;
    info.dim_los.push_back(fixed->lo);
    info.dim_sizes.push_back(fixed->size);
    info.dim_descending.push_back(fixed->descending);
  }
  return info;
}

static void BindAssocArg(const AssocArrayObject* src, const FunctionArg& formal,
                         SimContext& ctx, Arena& arena) {
  auto* dst =
      ctx.CreateAssocArray(formal.name, src->elem_width, src->is_string_key);
  if (formal.direction != Direction::kOutput) {
    for (const auto& [kKey, kVal] : src->int_data)
      dst->int_data[kKey] = OwnRhsWords(kVal, arena);
    for (const auto& [kKey, kVal] : src->str_data)
      dst->str_data[kKey] = OwnRhsWords(kVal, arena);
  }
  dst->has_default = src->has_default;
  dst->default_value = OwnRhsWords(src->default_value, arena);
  dst->index_width = src->index_width;
  dst->is_wildcard = src->is_wildcard;
  ShareAssocElementType(dst, *src);
  dst->is_signed = DeclaredTypeIsSigned(formal.data_type, ctx);
  dst->holds_virtual_interfaces =
      DeclaresAVirtualInterface(formal.data_type, ctx);
  ShapePackedElements(&formal.data_type, dst, ctx, arena);
  dst->index_class = src->index_class;
  dst->index_type_name = src->index_type_name;
}

namespace {

struct LevelSizeMismatch {
  size_t dim = 0;
  size_t want = 0;
  size_t got = 0;
};

bool FlattenElementQueues(const QueueObject& q,
                          const std::vector<uint32_t>& sizes, size_t d,
                          std::vector<Logic4Vec>& out,
                          LevelSizeMismatch& mismatch) {
  if (q.elements.size() != sizes[d]) {
    mismatch = {d + 1, sizes[d], q.elements.size()};
    return false;
  }
  if (d + 1 == sizes.size()) {
    out.insert(out.end(), q.elements.begin(), q.elements.end());
    return true;
  }
  for (uint64_t pos = 0; pos < q.elements.size(); ++pos) {
    auto it = q.element_queues.find(q.ElementQueueKeyAt(pos));
    if (it == q.element_queues.end() || it->second == nullptr) {
      mismatch = {d + 2, sizes[d + 1], 0};
      return false;
    }
    if (!FlattenElementQueues(*it->second, sizes, d + 1, out, mismatch)) {
      return false;
    }
  }
  return true;
}

struct QueueFormalBinding {
  const QueueObject& src_q;
  const FunctionArg& formal;
  SourceLoc loc;
};

}  // namespace

static void ReportFormalSizeMismatch(const LevelSizeMismatch& mismatch,
                                     bool names_dimension, SourceLoc loc,
                                     SimContext& ctx) {
  std::string text = "array size mismatch: formal expects " +
                     std::to_string(mismatch.want) + " elements";
  if (names_dimension) text += " in dimension " + std::to_string(mismatch.dim);
  ctx.GetDiag().Error(loc,
                      text + ", actual has " + std::to_string(mismatch.got),
                      Subclause("7.7"));
}

static bool BindQueueToMultiDimFormal(const QueueFormalBinding& binding,
                                      ArrayInfo shape, SimContext& ctx,
                                      Arena& arena) {
  const QueueObject& src_q = binding.src_q;
  const FunctionArg& formal = binding.formal;
  bool is_output = formal.direction == Direction::kOutput;
  std::vector<Logic4Vec> leaves;
  LevelSizeMismatch mismatch;
  if (!is_output &&
      !FlattenElementQueues(src_q, shape.dim_sizes, 0, leaves, mismatch)) {
    ReportFormalSizeMismatch(mismatch, true, binding.loc, ctx);
    return true;
  }
  shape.is_4state = src_q.is_4state;
  ctx.RegisterArrayInScope(formal.name, shape);
  uint32_t count = ArrayElementCount(shape);
  for (uint32_t k = 0; k < count; ++k) {
    auto dst = std::string(formal.name) + ArrayElementSuffixAt(shape, k);
    auto* dst_var = ctx.CreateLocalVariable(
        *arena.Create<std::string>(std::move(dst)), src_q.elem_width);
    MarkDeclaredType(dst_var, formal.data_type, ctx);
    dst_var->value = is_output ? MakeLogic4VecVal(arena, src_q.elem_width, 0)
                               : OwnRhsWords(leaves[k], arena);
  }
  return true;
}

static bool BindQueueToFixedFormal(QueueObject* src_q,
                                   const FunctionArg& formal, SimContext& ctx,
                                   Arena& arena, SourceLoc loc) {
  auto shape = FixedFormalShape(formal, src_q->elem_width, ctx, arena);
  if (!shape) return false;
  if (!shape->dim_sizes.empty()) {
    return BindQueueToMultiDimFormal({*src_q, formal, loc}, *shape, ctx, arena);
  }
  bool is_output = formal.direction == Direction::kOutput;
  if (!is_output && src_q->elements.size() != shape->size) {
    ReportFormalSizeMismatch(
        LevelSizeMismatch{
            .dim = 1, .want = shape->size, .got = src_q->elements.size()},
        false, loc, ctx);
    return true;
  }
  shape->is_4state = src_q->is_4state;
  ctx.RegisterArrayInScope(formal.name, *shape);
  for (uint32_t k = 0; k < shape->size; ++k) {
    auto dst = std::string(formal.name) + "[" +
               std::to_string(ElementIndexAt(*shape, k)) + "]";
    auto* dst_var = ctx.CreateLocalVariable(
        *arena.Create<std::string>(std::move(dst)), src_q->elem_width);
    MarkDeclaredType(dst_var, formal.data_type, ctx);
    dst_var->value = is_output ? MakeLogic4VecVal(arena, src_q->elem_width, 0)
                               : OwnRhsWords(src_q->elements[k], arena);
  }
  return true;
}

namespace {

struct QueueFormal {
  const FunctionArg& formal;
  std::string_view package;
  SourceLoc loc;
};

}  // namespace

static const ModuleItem* PackageTypedefItem(const DataType& type,
                                            std::string_view package,
                                            SimContext& ctx) {
  if (package.empty() || !type.scope_name.empty()) return nullptr;
  return ctx.FindTypedefItem(std::string(package) +
                             "::" + std::string(type.type_name));
}

static const ModuleItem* TypedefSeenFromCallee(const DataType& type,
                                               std::string_view package,
                                               SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed) return nullptr;
  if (const ModuleItem* own = PackageTypedefItem(type, package, ctx))
    return own;
  return TypedefItemSeenFrom(type, ctx.CurrentMethodClass(), ctx);
}

static const ModuleItem* FormalTypedefItem(const QueueFormal& site,
                                           SimContext& ctx) {
  return TypedefSeenFromCallee(site.formal.data_type, site.package, ctx);
}

static std::vector<FixedDimShape> FormalRowDims(const QueueFormal& site,
                                                SimContext& ctx, Arena& arena) {
  const std::vector<Expr*>& own = site.formal.unpacked_dims;
  std::vector<const Expr*> dims(own.begin() + 1, own.end());
  if (const ModuleItem* td = FormalTypedefItem(site, ctx))
    dims.insert(dims.end(), td->unpacked_dims.begin(), td->unpacked_dims.end());
  std::vector<FixedDimShape> rows;
  rows.reserve(dims.size());
  for (const Expr* dim : dims) {
    std::optional<FixedDim> fixed = FixedDimOf(dim, ctx, arena);
    if (!fixed) return {};
    rows.push_back(FixedDimShape{fixed->size, fixed->lo, fixed->descending});
  }
  return rows;
}

static void MirrorElementShape(const QueueObject& src_q, QueueObject* dst_q) {
  dst_q->nested_queue_levels = src_q.nested_queue_levels;
  dst_q->dynamic_levels =
      (dst_q->dynamic_levels & 1U) | (src_q.dynamic_levels & ~1U);
  dst_q->element_array_size = src_q.element_array_size;
  dst_q->element_array_lo = src_q.element_array_lo;
  dst_q->element_array_descending = src_q.element_array_descending;
  dst_q->element_inner_dims = src_q.element_inner_dims;
  dst_q->element_subject = src_q.element_subject;
}

static void ShapeElementArrays(const std::vector<FixedDimShape>& rows,
                               QueueObject* dst_q) {
  dst_q->nested_queue_levels = static_cast<uint32_t>(rows.size() - 1);
  dst_q->element_array_size = rows[0].size;
  dst_q->element_array_lo = rows[0].lo;
  dst_q->element_array_descending = rows[0].descending;
  dst_q->element_inner_dims.assign(rows.begin() + 1, rows.end());
}

static void BindFormalRows(const QueueObject& src_q, const QueueFormal& site,
                           QueueObject* dst_q, SimContext& ctx, Arena& arena) {
  if (!src_q.elements_are_queues) return;
  dst_q->elements_are_queues = true;
  const std::vector<FixedDimShape> kRows = FormalRowDims(site, ctx, arena);
  if (kRows.empty()) {
    MirrorElementShape(src_q, dst_q);
  } else {
    ShapeElementArrays(kRows, dst_q);
    dst_q->element_subject = DeclaredElementSubject(
        site.formal.data_type, dst_q->elem_width, dst_q->is_signed, ctx, arena);
  }
  CopyElementQueues(src_q, dst_q, arena);
}

static bool TryBindQueueArg(QueueObject* src_q, const QueueFormal& site,
                            SimContext& ctx, Arena& arena) {
  const FunctionArg& formal = site.formal;
  if (formal.unpacked_dims.empty()) return false;
  const Expr* dim = formal.unpacked_dims[0];
  if (dim != nullptr && !IsQueueDim(dim)) {
    return BindQueueToFixedFormal(src_q, formal, ctx, arena, site.loc);
  }
  auto* dst_q = ctx.CreateQueue(
      formal.name, src_q->elem_width, src_q->max_size,
      IntegralElementIs4State(formal.data_type, src_q->is_4state, ctx));
  dst_q->is_signed = DeclaredTypeIsSigned(formal.data_type, ctx);
  dst_q->dynamic_levels = DynamicLevelsFrom(formal.unpacked_dims, 0) & 1U;
  ShapePackedElements(&formal.data_type, dst_q, ctx, arena);
  dst_q->element_kind = DeclaredElementKind(formal.data_type, ctx);
  dst_q->holds_class_handles =
      !DeclaredClassKey(formal.data_type, ctx, arena).empty();
  dst_q->holds_virtual_interfaces =
      DeclaresAVirtualInterface(formal.data_type, ctx);
  BindNamedLayout(formal.name, formal.data_type, ctx);
  if (formal.direction != Direction::kOutput) {
    dst_q->elements.reserve(src_q->elements.size());
    for (const auto& elem : src_q->elements)
      dst_q->elements.push_back(OwnRhsWords(elem, arena));
  }
  dst_q->AssignFreshIds();
  BindFormalRows(*src_q, site, dst_q, ctx, arena);
  return true;
}

static bool RunningObjectProperty(const Expr* name, SimContext& ctx,
                                  ClassObject*& obj, std::string& key) {
  if (!StartsAtAClassMember(name, ctx)) return false;
  obj = ctx.CurrentThis();
  if (obj == nullptr) return false;
  key = obj->ValueName(name->text, obj->LevelRunning(ctx.CurrentMethodClass()));
  return obj->FindPropertyValue(key) != nullptr;
}

bool RefPropertyTarget(const Expr* actual, SimContext& ctx, Arena& arena,
                       ClassObject*& obj, std::string& key) {
  if (actual->kind == ExprKind::kIdentifier)
    return RunningObjectProperty(actual, ctx, obj, key);
  if (actual->kind == ExprKind::kSelect && actual->index != nullptr &&
      actual->index_end == nullptr && actual->base != nullptr &&
      actual->base->kind == ExprKind::kMemberAccess) {
    ClassArrayRef ref;
    if (!ResolveClassArray(actual->base, ctx, arena, ref) ||
        ref.obj == nullptr || ref.static_owner != nullptr ||
        ClassArrayHoldsSubarrays(ref)) {
      return false;
    }
    Logic4Vec idx = EvalExpr(actual->index, ctx, arena);
    if (HasUnknownBits(idx)) return false;
    obj = ref.obj;
    key = ClassArrayRefElementKey(ref, static_cast<int64_t>(idx.ToUint64()));
    return obj->FindPropertyValue(key) != nullptr;
  }
  if (actual->kind != ExprKind::kMemberAccess || actual->is_scope_resolution ||
      actual->lhs == nullptr || actual->rhs == nullptr ||
      actual->rhs->kind != ExprKind::kIdentifier) {
    return false;
  }
  obj = ObjectHoldingMember(actual->lhs, ctx, arena);
  if (obj == nullptr || obj->type == nullptr ||
      obj->type->StaticPropertyDeclarer(actual->rhs->text) != nullptr) {
    return false;
  }
  key = obj->ValueName(actual->rhs->text,
                       ClassSearchedThrough(actual, *obj, ctx));
  return obj->FindPropertyValue(key) != nullptr;
}

static bool StartsAtX(const DataType& type, const SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed) return Is4stateType(type.kind);
  std::string key =
      type.scope_name.empty()
          ? std::string(type.type_name)
          : std::string(type.scope_name) + "::" + std::string(type.type_name);
  if (const EnumTypeInfo* e = ctx.FindEnumType(key)) return e->is_4state;
  if (const StructTypeInfo* s = ctx.FindStructType(key))
    return s->is_packed && HasFourStateMember(*s);
  return Is4stateType(ctx.FindTypeKind(key));
}

Logic4Vec OutputFormalDefault(const DataType& type, uint32_t width,
                              const SimContext& ctx, Arena& arena) {
  return StartsAtX(type, ctx) ? MakeAllX(arena, width)
                              : MakeLogic4VecVal(arena, width, 0);
}

struct FixedActual {
  ArrayInfo info;
  std::vector<Logic4Vec> values;
  std::vector<const QueueObject*> queues;
};

static FixedActual ReadDeclaredFixedArray(const std::string& key,
                                          const ArrayInfo& info,
                                          SimContext& ctx) {
  FixedActual actual{.info = info, .values = {}, .queues = {}};
  const uint32_t kCount = ArrayElementCount(info);
  actual.values.reserve(kCount);
  for (uint32_t k = 0; k < kCount; ++k) {
    const std::string kElement = key + ArrayElementSuffixAt(info, k);
    actual.values.push_back(ctx.FindVariable(kElement)->value);
    if (info.elements_are_queues)
      actual.queues.push_back(ctx.FindQueue(kElement));
  }
  return actual;
}

static std::optional<FixedActual> ReadFixedArray(const std::string& key,
                                                 SimContext& ctx) {
  const ArrayInfo* info = ctx.FindArrayInfo(key);
  if (info == nullptr) return std::nullopt;
  return ReadDeclaredFixedArray(key, *info, ctx);
}

static std::optional<FixedActual> ReadFixedActual(const Expr* call_arg,
                                                  SimContext& ctx) {
  CalleeScopeAside aside(ctx);
  return ReadFixedArray(IdentifierLookupKey(call_arg), ctx);
}

static void CopyQueueElement(std::string_view name, const QueueObject& src,
                             bool with_values, SimContext& ctx, Arena& arena) {
  QueueObject* dst =
      ctx.CreateQueue(name, src.elem_width, src.max_size, src.is_4state);
  dst->is_signed = src.is_signed;
  dst->elem_type_kind = src.elem_type_kind;
  dst->holds_class_handles = src.holds_class_handles;
  dst->holds_events = src.holds_events;
  dst->element_kind = src.element_kind;
  dst->elements_are_queues = src.elements_are_queues;
  dst->dynamic_levels = src.dynamic_levels;
  dst->element_shape = src.element_shape;
  MirrorElementShape(src, dst);
  if (with_values) {
    dst->elements.reserve(src.elements.size());
    for (const Logic4Vec& value : src.elements)
      dst->elements.push_back(OwnRhsWords(value, arena));
  }
  dst->AssignFreshIds();
  if (dst->elements_are_queues) CopyElementQueues(src, dst, arena);
}

static void BindFixedArrayArg(const FunctionArg& formal,
                              const FixedActual& actual, SimContext& ctx,
                              Arena& arena) {
  const ArrayInfo& info = actual.info;
  ArrayInfo shape = info;
  auto own = FixedFormalShape(formal, info.elem_width, ctx, arena);
  if (own && own->size == info.size && own->dim_sizes == info.dim_sizes) {
    shape.lo = own->lo;
    shape.is_descending = own->is_descending;
    shape.dim_los = own->dim_los;
    shape.dim_descending = own->dim_descending;
  }
  shape.holds_virtual_interfaces =
      DeclaresAVirtualInterface(formal.data_type, ctx);
  ctx.RegisterArrayInScope(formal.name, shape);
  BindNamedLayout(formal.name, formal.data_type, ctx);
  uint32_t count = ArrayElementCount(info);
  const bool kTakesValues = formal.direction != Direction::kOutput;
  for (uint32_t k = 0; k < count; ++k) {
    const auto* dst = arena.Create<std::string>(std::string(formal.name) +
                                                ArrayElementSuffixAt(shape, k));
    Logic4Vec val = actual.values[k];
    if (!kTakesValues)
      val = OutputFormalDefault(formal.data_type, val.width, ctx, arena);
    auto* dst_var = ctx.CreateLocalVariable(*dst, val.width);
    MarkDeclaredType(dst_var, formal.data_type, ctx);
    dst_var->value = OwnRhsWords(val, arena);
    RecordPackedRange(&formal.data_type, dst_var, ctx, arena);
    if (!actual.queues.empty())
      CopyQueueElement(*dst, *actual.queues[k], kTakesValues, ctx, arena);
  }
}

ArrayInfo ClassArrayShape(const ClassArrayRef& ref) {
  ArrayInfo info;
  info.lo = static_cast<uint32_t>(ref.lo);
  info.size = ref.size;
  info.elem_width = ref.prop->width;
  info.is_descending = !ref.prop->is_dynamic && ref.prop->array_descending;
  info.is_4state = ref.prop->is_4state;
  return info;
}

static bool TryBindPropertyArrayArg(const Expr* call_arg,
                                    const QueueFormal& site, SimContext& ctx,
                                    Arena& arena) {
  const FunctionArg& formal = site.formal;
  AssocArrayObject* assoc = nullptr;
  QueueObject* queue = nullptr;
  QueueObject elements;
  bool is_class_array = false;
  {
    CalleeScopeAside aside(ctx);
    assoc = FindAssocArrayOfBase(call_arg, ctx, arena);
    if (assoc == nullptr) queue = FindQueueOfBase(call_arg, ctx, arena);
    ClassArrayRef ref;
    if (assoc == nullptr && queue == nullptr &&
        ResolveClassArray(call_arg, ctx, arena, ref)) {
      ArrayInfo shape = ClassArrayShape(ref);
      elements.elem_width = shape.elem_width;
      elements.is_4state = shape.is_4state;
      elements.element_kind = PropertyElementKind(*ref.prop);
      for (uint32_t k = 0; k < shape.size; ++k) {
        elements.elements.push_back(OwnRhsWords(
            ReadClassArrayElement(ref, ElementIndexAt(shape, k), ctx, arena),
            arena));
      }
      is_class_array = true;
    }
  }
  if (assoc != nullptr) {
    BindAssocArg(assoc, formal, ctx, arena);
    return true;
  }
  if (is_class_array) queue = &elements;
  if (queue == nullptr) return false;
  return TryBindQueueArg(queue, site, ctx, arena);
}

constexpr std::string_view kStagedActual = " actual";

static DataType WithoutPackedDims(DataType type) {
  type.packed_dim_left = nullptr;
  type.packed_dim_right = nullptr;
  type.extra_packed_dims.clear();
  return type;
}

static DataType ElementTypeSeenFromCallee(const DataType& type,
                                          std::string_view package,
                                          SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed) return type;
  if (std::string_view key = NamedLayoutKey(type, ctx); !key.empty()) {
    DataType keyed = type;
    keyed.type_name = key;
    keyed.scope_name = {};
    keyed.outer_scope_names.clear();
    return keyed;
  }
  const DataType kBare = WithoutPackedDims(type);
  const DataType* own = type.scope_name.empty()
                            ? RunningTypeActual(type.type_name, ctx)
                            : nullptr;
  if (own == nullptr) own = RunningClassScalarType(kBare, ctx);
  if (own != nullptr) return StackedOnNamedType(type, *own);
  DataType seen = type;
  if (PackageTypedefItem(type, package, ctx) != nullptr) {
    seen.scope_name = package;
  } else if (type.scope_name.empty()) {
    const std::string_view kClass = DeclaredClassKeyInScope(
        type, ctx.CurrentMethodClass(), ctx, ctx.GetArena());
    if (!kClass.empty()) seen.type_name = kClass;
  }
  return seen;
}

static std::optional<FunctionArg> ShapeFormalInCallee(const QueueFormal& site,
                                                      SimContext& ctx,
                                                      Arena& arena) {
  InstancePrefixOverride in_callee(ctx.InstancePrefixOverride(),
                                   CalleeInstancePrefix(ctx));
  FunctionArg shaped = site.formal;
  const DataType* element = &site.formal.data_type;
  for (const DataType* at = element;;) {
    const ModuleItem* td = TypedefSeenFromCallee(*at, site.package, ctx);
    if (td == nullptr) break;
    at = &td->typedef_type;
    if (td->unpacked_dims.empty()) continue;
    shaped.unpacked_dims.insert(shaped.unpacked_dims.end(),
                                td->unpacked_dims.begin(),
                                td->unpacked_dims.end());
    element = at;
  }
  if (shaped.unpacked_dims.empty()) return std::nullopt;
  shaped.data_type = ElementTypeSeenFromCallee(*element, site.package, ctx);
  return FoldedFormal(shaped, ctx, arena);
}

static const FunctionArg* CalleeShapedFormal(const QueueFormal& site,
                                             SimContext& ctx, Arena& arena) {
  CalleeFormalKey key(&site.formal, ctx.CurrentMethodClass(),
                      CalleeInstancePrefix(ctx));
  auto& shaped = ctx.CalleeShapedFormals();
  auto it = shaped.find(key);
  if (it == shaped.end()) {
    it = shaped.emplace(std::move(key), ShapeFormalInCallee(site, ctx, arena))
             .first;
  }
  return it->second.has_value() ? &*it->second : nullptr;
}

static bool FirstDimIsVariable(const FunctionArg& formal) {
  const Expr* dim = formal.unpacked_dims.front();
  return dim == nullptr || IsQueueDim(dim);
}

static bool FirstDimIsAssociative(const FunctionArg& formal, SimContext& ctx) {
  const Expr* dim = formal.unpacked_dims.front();
  return dim != nullptr && IsAssocIndexDim(dim, ctx);
}

namespace {

struct StagedArray {
  const AssocArrayObject* assoc = nullptr;
  QueueObject* queue = nullptr;
  FixedActual fixed;
};

}  // namespace

static StagedArray StageNamed(std::string_view name, const FunctionArg& shape,
                              SimContext& ctx) {
  StagedArray staged;
  if (FirstDimIsAssociative(shape, ctx)) {
    staged.assoc = ctx.FindAssocArray(name);
  } else if (FirstDimIsVariable(shape)) {
    staged.queue = ctx.FindQueue(name);
  } else {
    staged.fixed = ReadDeclaredFixedArray(std::string(name),
                                          *ctx.FindArrayInfo(name), ctx);
  }
  return staged;
}

static bool BindStaged(const StagedArray& staged, const QueueFormal& site,
                       SimContext& ctx, Arena& arena) {
  if (staged.assoc != nullptr) {
    BindAssocArg(staged.assoc, site.formal, ctx, arena);
    return true;
  }
  if (staged.queue != nullptr)
    return TryBindQueueArg(staged.queue, site, ctx, arena);
  BindFixedArrayArg(site.formal, staged.fixed, ctx, arena);
  return true;
}

static const Stmt* StagingDecl(Expr* call_arg, const FunctionArg* shaped,
                               const FunctionArg& shape, SimContext& ctx,
                               Arena& arena) {
  const Stmt*& decl = ctx.StagedActualDecls()[{call_arg, shaped}];
  if (decl == nullptr) {
    auto* staged = arena.Create<Stmt>();
    staged->kind = StmtKind::kVarDecl;
    staged->range = call_arg->range;
    staged->var_decl_type = shape.data_type;
    staged->var_name = kStagedActual;
    staged->var_unpacked_dims = shape.unpacked_dims;
    staged->var_init =
        shape.direction == Direction::kOutput ? nullptr : call_arg;
    staged->var_is_automatic = true;
    decl = staged;
  }
  return decl;
}

static const Stmt* StagingAssign(Expr* actual, SimContext& ctx, Arena& arena) {
  const Stmt*& assign = ctx.StagedActualWritebacks()[actual];
  if (assign == nullptr) {
    auto* source = arena.Create<Expr>();
    source->kind = ExprKind::kIdentifier;
    source->range = actual->range;
    source->text = kStagedActual;
    auto* stmt = arena.Create<Stmt>();
    stmt->kind = StmtKind::kBlockingAssign;
    stmt->range = actual->range;
    stmt->lhs = actual;
    stmt->rhs = source;
    assign = stmt;
  }
  return assign;
}

static bool StagesAsVariableSize(const Expr* call_arg, const FunctionArg& shape,
                                 SimContext& ctx) {
  if (shape.direction == Direction::kOutput) return false;
  const Expr* pattern = UnwrapTypedPattern(call_arg);
  if (pattern->kind == ExprKind::kAssignmentPattern) return false;
  return std::ranges::all_of(shape.unpacked_dims, [&ctx](const Expr* dim) {
    return dim != nullptr && !IsQueueDim(dim) && !IsAssocIndexDim(dim, ctx);
  });
}

static bool BindStagedQueueToFixed(const QueueObject& src_q,
                                   const QueueFormal& site, SimContext& ctx,
                                   Arena& arena) {
  std::optional<ArrayInfo> shape =
      FixedFormalShape(site.formal, src_q.elem_width, ctx, arena);
  if (!shape) return false;
  const bool kMultiDim = !shape->dim_sizes.empty();
  const std::vector<uint32_t> kSizes =
      kMultiDim ? shape->dim_sizes : std::vector<uint32_t>{shape->size};
  FixedActual actual{.info = *shape, .values = {}, .queues = {}};
  LevelSizeMismatch mismatch;
  if (!FlattenElementQueues(src_q, kSizes, 0, actual.values, mismatch)) {
    ReportFormalSizeMismatch(mismatch, kMultiDim, site.loc, ctx);
    return true;
  }
  BindFixedArrayArg(site.formal, actual, ctx, arena);
  return true;
}

static bool TryBindStagedArrayArg(Expr* call_arg, const QueueFormal& site,
                                  SimContext& ctx, Arena& arena) {
  const FunctionArg* shaped = CalleeShapedFormal(site, ctx, arena);
  if (shaped == nullptr) return false;
  const QueueFormal kOwn{*shaped, site.package, site.loc};
  const bool kVariableSize = StagesAsVariableSize(call_arg, kOwn.formal, ctx);
  FunctionArg shape = kOwn.formal;
  if (kVariableSize) shape.unpacked_dims.front() = nullptr;
  StagedArray staged;
  {
    CalleeScopeAside aside(ctx);
    ctx.PushScope();
    ExecFuncVarDecl(StagingDecl(call_arg, shaped, shape, ctx, arena),
                    StaticFrame{.name = {}, .is_static_sub = false}, ctx,
                    arena);
    staged = StageNamed(kStagedActual, shape, ctx);
    ctx.PopScope();
  }
  if (kVariableSize)
    return BindStagedQueueToFixed(*staged.queue, kOwn, ctx, arena);
  return BindStaged(staged, kOwn, ctx, arena);
}

static bool TryBindFixedNamedArg(Expr* call_arg, const QueueFormal& site,
                                 SimContext& ctx, Arena& arena) {
  std::optional<FixedActual> actual = ReadFixedActual(call_arg, ctx);
  if (!actual) return false;
  const FunctionArg* shaped = CalleeShapedFormal(site, ctx, arena);
  if (shaped != nullptr && FirstDimIsVariable(*shaped))
    return TryBindStagedArrayArg(call_arg, site, ctx, arena);
  BindFixedArrayArg(site.formal, *actual, ctx, arena);
  return true;
}

static bool TryBindNamedArrayArg(Expr* call_arg, const QueueFormal& site,
                                 SimContext& ctx, Arena& arena) {
  const FunctionArg& formal = site.formal;
  if (auto* src = ctx.FindAssocArray(IdentifierLookupKey(call_arg))) {
    BindAssocArg(src, formal, ctx, arena);
    return true;
  }
  if (auto* src_q = ctx.FindQueue(IdentifierLookupKey(call_arg)))
    return TryBindQueueArg(src_q, site, ctx, arena);
  if (TryBindFixedNamedArg(call_arg, site, ctx, arena)) return true;
  if (formal.unpacked_dims.empty()) return false;
  return TryBindPropertyArrayArg(call_arg, site, ctx, arena);
}

bool TryBindArrayArg(Expr* call_arg, const FunctionArg& formal,
                     const ModuleItem* func, SimContext& ctx, Arena& arena) {
  if (!call_arg) return false;
  const QueueFormal kSite{formal, ctx.SubroutinePackage(func),
                          call_arg->range.start};
  if (call_arg->kind == ExprKind::kMemberAccess &&
      !formal.unpacked_dims.empty() &&
      TryBindPropertyArrayArg(call_arg, kSite, ctx, arena)) {
    return true;
  }
  if (call_arg->kind == ExprKind::kIdentifier)
    return TryBindNamedArrayArg(call_arg, kSite, ctx, arena);
  return TryBindStagedArrayArg(call_arg, kSite, ctx, arena);
}

static bool NamesStructMemberArray(const Expr* actual, SimContext& ctx) {
  CalleeScopeAside aside(ctx);
  size_t depth = 0;
  return MemberArrayOperand(actual, ctx, depth) != nullptr;
}

bool TryWritebackStagedArray(const FunctionArg& formal, Expr* actual,
                             const ModuleItem* func, SimContext& ctx,
                             Arena& arena) {
  if (actual->kind == ExprKind::kIdentifier) return false;
  if (actual->kind == ExprKind::kMemberAccess &&
      !NamesStructMemberArray(actual, ctx))
    return false;
  const QueueFormal kSite{formal, ctx.SubroutinePackage(func),
                          actual->range.start};
  const FunctionArg* shaped = CalleeShapedFormal(kSite, ctx, arena);
  if (shaped == nullptr) return false;
  FunctionArg staged_formal = *shaped;
  const StagedArray kStaged = StageNamed(formal.name, staged_formal, ctx);
  staged_formal.name = kStagedActual;
  staged_formal.direction = Direction::kInput;
  CalleeScopeAside aside(ctx);
  ctx.PushScope();
  BindStaged(kStaged, QueueFormal{staged_formal, kSite.package, kSite.loc}, ctx,
             arena);
  ExecBlockingAssignImpl(StagingAssign(actual, ctx, arena), ctx, arena);
  ctx.PopScope();
  return true;
}

static std::vector<std::string_view> ElementNames(std::string_view name,
                                                  const ArrayInfo& info,
                                                  Arena& arena) {
  std::vector<std::string_view> names;
  names.reserve(info.size);
  for (uint32_t k = 0; k < info.size; ++k) {
    names.emplace_back(*arena.Create<std::string>(
        std::string(name) + "[" + std::to_string(info.lo + k) + "]"));
  }
  return names;
}

static void RestoreStaticElements(std::string_view frame, std::string_view name,
                                  SimContext& ctx, Arena& arena) {
  const ArrayInfo* info = ctx.FindArrayInfo(name);
  if (info == nullptr) return;
  for (std::string_view elem : ElementNames(name, *info, arena)) {
    if (Variable* kept = ctx.FindStaticFuncVar(frame, elem))
      ctx.AliasLocalVariable(elem, kept);
  }
}

static void RetainStaticElements(std::string_view frame, std::string_view name,
                                 SimContext& ctx, Arena& arena) {
  const ArrayInfo* info = ctx.FindArrayInfo(name);
  if (info == nullptr) return;
  for (std::string_view elem : ElementNames(name, *info, arena)) {
    if (Variable* var = ctx.FindLocalVariable(elem))
      ctx.SaveStaticFuncVar(frame, elem, var);
  }
}

void KeepStaticArrayFormal(const ModuleItem* func, const FunctionArg& formal,
                           SimContext& ctx, Arena& arena) {
  if (func == nullptr || !func->is_static || func->is_automatic) return;
  if (formal.direction == Direction::kOutput &&
      RestoreStaticAggregate(func->name, formal.name, ctx)) {
    RestoreStaticElements(func->name, formal.name, ctx, arena);
    return;
  }
  RetainStaticAggregate(func->name, formal.name, ctx, arena);
  RetainStaticElements(func->name, formal.name, ctx, arena);
}

}  // namespace delta
