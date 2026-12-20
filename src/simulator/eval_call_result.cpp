#include "simulator/eval_call_result.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/covergroup_instance.h"
#include "simulator/dyn_struct_member.h"
#include "simulator/element_queue_rows.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_select_assoc.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/struct_string_member.h"

namespace delta {

bool SelectsNamedMember(const Expr* expr) {
  return expr != nullptr && expr->kind == ExprKind::kMemberAccess &&
         !expr->is_scope_resolution && expr->rhs != nullptr &&
         expr->rhs->kind == ExprKind::kIdentifier;
}

namespace {

bool IsCall(const Expr* expr) {
  return expr->kind == ExprKind::kCall || expr->kind == ExprKind::kSystemCall;
}

bool RootedAtCall(const Expr* side) {
  if (side == nullptr) return false;
  if (IsCall(side)) return true;
  return SelectsNamedMember(side) && RootedAtCall(side->lhs);
}

bool SelectsMemberOfCallResult(const Expr* expr) {
  return SelectsNamedMember(expr) && RootedAtCall(expr->lhs);
}

const Expr* CallReceiverStartsAt(const Expr* side) {
  while (side != nullptr && !IsCall(side)) {
    if (SelectsNamedMember(side)) {
      side = side->lhs;
    } else if (side->kind == ExprKind::kSelect && side->index != nullptr) {
      side = side->base;
    } else {
      return nullptr;
    }
  }
  return side;
}

ModuleItem* ResolveMethodOnObject(const ClassObject* obj, std::string_view name,
                                  const ClassTypeInfo** owner) {
  ModuleItem* method = obj->ResolveVirtualMethod(name, owner);
  if (method == nullptr)
    method = obj->ResolveMethodForType(name, obj->type, owner);
  return method;
}

struct ReturnedRecord {
  std::optional<ReturnedAggregate> aggregate;
  std::string tag;
  const StructTypeInfo* layout = nullptr;
};

struct ReturnedAggregateRegister {
  std::vector<ReturnedRecord> bodies;
  ReturnedRecord completed;
  int evaluations = 0;
  const Expr* held_base = nullptr;
  std::optional<ReturnedAggregate> held_aggregate;
  const StructTypeInfo* held_layout = nullptr;
};

ReturnedAggregateRegister& Register() {
  static thread_local ReturnedAggregateRegister reg;
  return reg;
}

ReturnedAggregate CaptureArrayRows(std::string_view name, const ArrayInfo& info,
                                   SimContext& ctx, Arena& arena) {
  ReturnedAggregate agg;
  agg.elem_width = info.elem_width;
  agg.is_4state = info.is_4state;
  agg.dim_los = info.dim_los;
  agg.dim_sizes = info.dim_sizes;
  agg.dim_descending = info.dim_descending;
  CollectArrayLeaves(name, info, ctx, agg.elements);
  for (auto& elem : agg.elements) elem = OwnRhsWords(elem, arena);
  return agg;
}

std::optional<ReturnedAggregate> CaptureAssoc(const Expr* returned,
                                              SimContext& ctx, Arena& arena) {
  const AssocArrayObject* aa = FindAssocArrayOfBase(returned, ctx, arena);
  if (aa == nullptr) return std::nullopt;
  auto* copy = arena.Create<AssocArrayObject>(*aa);
  for (auto& entry : copy->int_data)
    entry.second = OwnRhsWords(entry.second, arena);
  for (auto& entry : copy->str_data)
    entry.second = OwnRhsWords(entry.second, arena);
  ReturnedAggregate agg;
  agg.elem_width = aa->elem_width;
  agg.is_4state = aa->is_4state;
  agg.assoc = copy;
  return agg;
}

std::optional<ReturnedAggregate> CaptureAggregate(const Expr* returned,
                                                  SimContext& ctx,
                                                  Arena& arena) {
  if (returned == nullptr || (returned->kind != ExprKind::kIdentifier &&
                              returned->kind != ExprKind::kMemberAccess)) {
    return std::nullopt;
  }
  if (auto assoc = CaptureAssoc(returned, ctx, arena)) return assoc;
  ReturnedAggregate agg;
  if (const QueueObject* q = FindQueueOfBase(returned, ctx, arena)) {
    agg.elem_width = q->elem_width;
    agg.is_4state = q->is_4state;
  } else {
    if (returned->kind != ExprKind::kIdentifier) return std::nullopt;
    const ArrayInfo* info = ctx.FindArrayInfo(returned->text);
    if (info == nullptr || info->is_dynamic || info->is_queue) {
      return std::nullopt;
    }
    if (info->dim_los.size() > 1) {
      return CaptureArrayRows(returned->text, *info, ctx, arena);
    }
    agg.elem_width = info->elem_width;
    agg.is_4state = info->is_4state;
    agg.lo = info->lo;
    agg.is_descending = info->is_descending;
  }
  CollectQueueElements(returned, ctx, arena, agg.elements);
  for (auto& elem : agg.elements) elem = OwnRhsWords(elem, arena);
  if (returned->kind == ExprKind::kIdentifier)
    agg.elem_layout = StructLayoutOfName(returned->text, ctx);
  return agg;
}

bool ReadLayoutMember(const StructTypeInfo* layout, const Expr* expr,
                      const Logic4Vec& value, Arena& arena, Logic4Vec& out) {
  if (layout == nullptr) return false;
  uint32_t bit_offset = 0;
  uint32_t width = 0;
  DataTypeKind kind = DataTypeKind::kLogic;
  if (!ResolveStructFieldPath(layout, expr->rhs->text, &bit_offset, &width,
                              &kind)) {
    return false;
  }
  out = ExtractBitField(arena, value, bit_offset, width);
  if (kind == DataTypeKind::kString) {
    out = StringMemberText(out, arena);
    return true;
  }
  if (!Is4stateType(kind)) CoerceTo2State(out);
  return true;
}

bool IsHandleNamePath(const Expr* e) {
  if (e == nullptr) return false;
  if (e->kind == ExprKind::kIdentifier) return true;
  return e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution &&
         e->rhs != nullptr && e->rhs->kind == ExprKind::kIdentifier &&
         IsHandleNamePath(e->lhs);
}

const ModuleItem* ScopedClassMethod(const Expr* access, SimContext& ctx,
                                    Arena& arena) {
  const std::string kName(access->rhs->text);
  for (const ClassTypeInfo* t =
           ctx.FindClassType(ScopedClassKey(access->lhs, arena));
       t != nullptr; t = t->parent) {
    auto it = t->methods.find(kName);
    if (it != t->methods.end()) return it->second;
  }
  return nullptr;
}

const ModuleItem* MemberCallMethod(const Expr* access, SimContext& ctx,
                                   Arena& arena) {
  if (access->is_scope_resolution) return ScopedClassMethod(access, ctx, arena);
  if (!IsHandleNamePath(access->lhs)) return nullptr;
  const ClassObject* obj =
      ctx.GetClassObject(EvalExpr(access->lhs, ctx, arena).ToUint64());
  const ClassTypeInfo* owner = nullptr;
  return obj == nullptr ? nullptr
                        : ResolveMethodOnObject(obj, access->rhs->text, &owner);
}

const ModuleItem* CalledSubroutine(const Expr* call, SimContext& ctx,
                                   Arena& arena) {
  if (const ModuleItem* func = FindSubroutineTarget(call, ctx, arena).func)
    return func;
  const Expr* access = call->lhs;
  if (access != nullptr && access->kind == ExprKind::kMemberAccess)
    return MemberCallMethod(access, ctx, arena);
  std::string_view bare = access == nullptr ? std::string_view(call->text)
                          : access->kind == ExprKind::kIdentifier
                              ? std::string_view(access->text)
                              : std::string_view{};
  const ClassObject* self = ctx.CurrentThis();
  const ClassTypeInfo* owner = nullptr;
  return self == nullptr ? nullptr : ResolveMethodOnObject(self, bare, &owner);
}

bool CallsDeclaredSubroutine(const Expr* call, SimContext& ctx, Arena& arena) {
  return CalledSubroutine(call, ctx, arena) != nullptr;
}

const StructTypeInfo* ElementLayoutOfCall(const Expr* call, SimContext& ctx,
                                          Arena& arena) {
  if (const StructTypeInfo* layout = CallResultStructLayout(call, ctx, arena))
    return layout;
  const Expr* access = call->lhs;
  if (access == nullptr || access->kind != ExprKind::kMemberAccess ||
      access->is_scope_resolution || access->lhs == nullptr ||
      access->lhs->kind != ExprKind::kIdentifier)
    return nullptr;
  return StructLayoutOfName(access->lhs->text, ctx);
}

bool TryElementOfCallResultMember(const Expr* expr, SimContext& ctx,
                                  Arena& arena, Logic4Vec& out) {
  const Expr* sel = expr->lhs;
  if (expr->is_scope_resolution || expr->rhs == nullptr ||
      expr->rhs->kind != ExprKind::kIdentifier || sel == nullptr ||
      sel->kind != ExprKind::kSelect || sel->index_end != nullptr ||
      sel->base == nullptr || sel->base->kind != ExprKind::kCall)
    return false;
  if (const StructTypeInfo* layout = ElementLayoutOfCall(sel->base, ctx, arena))
    return ReadLayoutMember(layout, expr, EvalExpr(sel, ctx, arena), arena,
                            out);
  if (!CallsDeclaredSubroutine(sel->base, ctx, arena)) return false;
  std::optional<ReturnedAggregate> returned;
  EvalWithReturnedAggregate(sel->base, ctx, arena, returned);
  Logic4Vec idx = EvalExpr(sel->index, ctx, arena);
  if (!returned || returned->elem_layout == nullptr || HasUnknownBits(idx)) {
    out = MakeLogic4VecVal(arena, 32, 0);
    return true;
  }
  Logic4Vec elem = ElementOfReturnedAggregate(
      *returned, static_cast<int64_t>(idx.ToUint64()), arena);
  if (!ReadLayoutMember(returned->elem_layout, expr, elem, arena, out))
    out = MakeLogic4VecVal(arena, 32, 0);
  return true;
}

}  // namespace

const ClassTypeInfo* CallResultClass(const Expr* call, SimContext& ctx) {
  const ModuleItem* func = CalledSubroutine(call, ctx, ctx.GetArena());
  return func != nullptr ? ctx.FindClassType(func->return_type.type_name)
                         : nullptr;
}

const StructTypeInfo* CallResultStructLayout(const Expr* call, SimContext& ctx,
                                             Arena& arena) {
  if (call->kind != ExprKind::kCall) return nullptr;
  const ModuleItem* func = FindSubroutineTarget(call, ctx, arena).func;
  if (func == nullptr || func->return_type.type_name.empty()) return nullptr;
  return ctx.FindStructType(func->return_type.type_name);
}

static Logic4Vec EvalCallKeepingLayout(
    const Expr* expr, SimContext& ctx, Arena& arena,
    std::optional<ReturnedAggregate>& returned, const StructTypeInfo*& layout) {
  returned.reset();
  layout = nullptr;
  if (expr->kind != ExprKind::kCall) return EvalExpr(expr, ctx, arena);
  auto& reg = Register();
  if (expr == reg.held_base) {
    returned = reg.held_aggregate;
    layout = reg.held_layout;
    return EvalExpr(expr, ctx, arena);
  }
  ++reg.evaluations;
  reg.completed.aggregate.reset();
  reg.completed.layout = nullptr;
  Logic4Vec value = EvalExpr(expr, ctx, arena);
  --reg.evaluations;
  returned = std::move(reg.completed.aggregate);
  layout = reg.completed.layout;
  reg.completed.aggregate.reset();
  reg.completed.layout = nullptr;
  return value;
}

static const Expr* HeldReceiverSide(const Expr* expr) {
  if (expr->kind == ExprKind::kCall)
    return SelectsNamedMember(expr->lhs) ? expr->lhs->lhs : nullptr;
  if (expr->kind == ExprKind::kMemberAccess)
    return SelectsNamedMember(expr) ? expr->lhs : nullptr;
  return expr->kind == ExprKind::kSelect && SelectsNamedMember(expr->base)
             ? expr->base->lhs
             : nullptr;
}

CallResultReceiverScope::CallResultReceiverScope(const Expr* call,
                                                 SimContext& ctx, Arena& arena)
    : ctx_(ctx) {
  const Expr* side = call != nullptr ? HeldReceiverSide(call) : nullptr;
  if (side == nullptr) return;
  const Expr* base = CallReceiverStartsAt(side);
  if (base == nullptr || base == Register().held_base) return;
  std::optional<ReturnedAggregate> returned;
  const StructTypeInfo* layout = nullptr;
  Logic4Vec value = EvalCallKeepingLayout(base, ctx, arena, returned, layout);
  auto& reg = Register();
  outer_base_ = reg.held_base;
  outer_aggregate_ = std::move(reg.held_aggregate);
  outer_layout_ = reg.held_layout;
  reg.held_base = base;
  reg.held_aggregate = std::move(returned);
  reg.held_layout = layout;
  ctx.SetDeferredArgSnapshot(base, value);
  base_ = base;
}

CallResultReceiverScope::~CallResultReceiverScope() { Release(); }

void CallResultReceiverScope::Release() {
  if (base_ == nullptr) return;
  ctx_.ClearDeferredArgSnapshot(base_);
  auto& reg = Register();
  reg.held_base = outer_base_;
  reg.held_aggregate = std::move(outer_aggregate_);
  reg.held_layout = outer_layout_;
  base_ = nullptr;
}

bool ReceiverStartsAtCall(const Expr* access) {
  return SelectsNamedMember(access) &&
         CallReceiverStartsAt(access->lhs) != nullptr;
}

bool StartsAtHeldCall(const Expr* side) {
  const Expr* call = CallReceiverStartsAt(side);
  return call != nullptr && call == Register().held_base;
}

FunctionBodyResultScope::FunctionBodyResultScope(SimContext& ctx) : ctx_(ctx) {
  auto& reg = Register();
  reg.bodies.emplace_back();
  const Logic4Vec* held = reg.held_base != nullptr
                              ? ctx.FindDeferredArgSnapshot(reg.held_base)
                              : nullptr;
  if (held == nullptr) return;
  set_aside_base_ = reg.held_base;
  set_aside_value_ = *held;
  set_aside_aggregate_ = std::move(reg.held_aggregate);
  set_aside_layout_ = reg.held_layout;
  ctx.ClearDeferredArgSnapshot(set_aside_base_);
  reg.held_base = nullptr;
  reg.held_aggregate.reset();
  reg.held_layout = nullptr;
}

FunctionBodyResultScope::~FunctionBodyResultScope() {
  auto& reg = Register();
  reg.completed = std::move(reg.bodies.back());
  reg.bodies.pop_back();
  if (set_aside_base_ == nullptr) return;
  ctx_.SetDeferredArgSnapshot(set_aside_base_, set_aside_value_);
  reg.held_base = set_aside_base_;
  reg.held_aggregate = std::move(set_aside_aggregate_);
  reg.held_layout = set_aside_layout_;
}

void RecordReturnedAggregate(const Expr* returned, SimContext& ctx,
                             Arena& arena) {
  auto& reg = Register();
  if (reg.evaluations == 0 || reg.bodies.empty()) return;
  reg.bodies.back().aggregate = CaptureAggregate(returned, ctx, arena);
}

void RecordReturnedTag(const Expr* returned) {
  auto& reg = Register();
  if (reg.evaluations == 0 || reg.bodies.empty()) return;
  if (returned == nullptr || returned->kind != ExprKind::kTagged ||
      returned->rhs == nullptr) {
    return;
  }
  reg.bodies.back().tag = std::string(returned->rhs->text);
}

void RecordReturnedVariableTag(const Expr* returned, SimContext& ctx) {
  auto& reg = Register();
  if (reg.evaluations == 0 || reg.bodies.empty()) return;
  if (returned == nullptr || returned->kind != ExprKind::kIdentifier) return;
  const StructTypeInfo* layout = StructLayoutOfName(returned->text, ctx);
  if (layout == nullptr || !layout->is_union) return;
  std::string_view tag = ctx.GetVariableTag(TagKeyOfName(returned->text, ctx));
  if (!tag.empty()) reg.bodies.back().tag = std::string(tag);
}

void RecordPoppedElement(ReturnedAggregate popped) {
  auto& reg = Register();
  if (reg.evaluations == 0) return;
  reg.completed.aggregate = std::move(popped);
}

void RecordReturnedLayout(const StructTypeInfo* layout) {
  auto& reg = Register();
  if (reg.evaluations == 0) return;
  reg.bodies.back().layout = layout;
}

static bool HoldsElements(const StructFieldInfo& field) {
  return field.is_dynamic || field.is_assoc || field.elem_count > 0;
}

static ReturnedAggregate AggregateOfMemberBits(const StructFieldInfo& field,
                                               const Logic4Vec& bits,
                                               SimContext& ctx, Arena& arena) {
  ReturnedAggregate agg;
  agg.is_4state = Is4stateType(field.type_kind);
  if (field.is_assoc) {
    AssocArrayObject* held = AssocMemberObject(bits, ctx);
    agg.assoc = held != nullptr ? held : AssocMemberEmpty(field, ctx);
    agg.elem_width = field.dyn_elem_width;
    return agg;
  }
  if (field.is_dynamic) {
    const QueueObject* held = DynMemberQueue(bits, ctx);
    if (held == nullptr) held = DynMemberEmpty(field);
    agg.elem_width = held->elem_width;
    for (const Logic4Vec& elem : held->elements)
      agg.elements.push_back(OwnRhsWords(elem, arena));
    return agg;
  }
  const uint32_t kWidth = field.width / field.elem_count;
  agg.elem_width = kWidth;
  agg.lo = static_cast<uint32_t>(std::min(field.elem_left, field.elem_right));
  agg.is_descending = field.elem_left > field.elem_right;
  for (uint32_t i = 0; i < field.elem_count; ++i)
    agg.elements.push_back(ExtractBitField(
        arena, bits, (field.elem_count - 1 - i) * kWidth, kWidth));
  return agg;
}

static bool SelectsMemberOfDirectCall(const Expr* expr) {
  return SelectsNamedMember(expr) && expr->lhs->kind == ExprKind::kCall;
}

std::optional<ReturnedAggregate> ArrayOfCallResult(const Expr* base,
                                                   SimContext& ctx,
                                                   Arena& arena) {
  std::optional<ReturnedAggregate> returned;
  const Expr* call = SelectsMemberOfDirectCall(base) ? base->lhs : base;
  if (call->kind == ExprKind::kCall &&
      (StartsAtHeldCall(call) || CallsDeclaredSubroutine(call, ctx, arena)))
    EvalWithReturnedAggregate(base, ctx, arena, returned);
  return returned;
}

static Logic4Vec EvalHoldingCall(const Expr* access, const Logic4Vec& value,
                                 const StructTypeInfo* layout, SimContext& ctx,
                                 Arena& arena) {
  auto& reg = Register();
  if (reg.held_base == access->lhs) return EvalExpr(access, ctx, arena);
  const Expr* outer_base = reg.held_base;
  std::optional<ReturnedAggregate> outer_aggregate =
      std::move(reg.held_aggregate);
  const StructTypeInfo* outer_layout = reg.held_layout;
  reg.held_base = access->lhs;
  reg.held_aggregate.reset();
  reg.held_layout = layout;
  ctx.SetDeferredArgSnapshot(access->lhs, value);
  Logic4Vec member = EvalExpr(access, ctx, arena);
  ctx.ClearDeferredArgSnapshot(access->lhs);
  reg.held_base = outer_base;
  reg.held_aggregate = std::move(outer_aggregate);
  reg.held_layout = outer_layout;
  return member;
}

static Logic4Vec EvalCallWithLayout(const Expr* call, SimContext& ctx,
                                    Arena& arena,
                                    const StructTypeInfo*& layout) {
  std::optional<ReturnedAggregate> whole_aggregate;
  const Logic4Vec kWhole =
      EvalCallKeepingLayout(call, ctx, arena, whole_aggregate, layout);
  if (layout == nullptr) layout = CallResultStructLayout(call, ctx, arena);
  return kWhole;
}

static Logic4Vec EvalReturnedMember(
    const Expr* access, SimContext& ctx, Arena& arena,
    std::optional<ReturnedAggregate>& returned) {
  const StructTypeInfo* layout = nullptr;
  const Logic4Vec kWhole = EvalCallWithLayout(access->lhs, ctx, arena, layout);
  const StructFieldInfo* field =
      layout == nullptr ? nullptr : FindStructField(layout, access->rhs->text);
  if (field == nullptr || !HoldsElements(*field))
    return EvalHoldingCall(access, kWhole, layout, ctx, arena);
  Logic4Vec bits =
      ExtractBitField(arena, kWhole, field->bit_offset, field->width);
  returned = AggregateOfMemberBits(*field, bits, ctx, arena);
  return bits;
}

const StructFieldInfo* CallResultField(const Expr* access, SimContext& ctx,
                                       Arena& arena) {
  if (!SelectsMemberOfDirectCall(access)) return nullptr;
  const auto& reg = Register();
  const StructTypeInfo* held =
      access->lhs == reg.held_base ? reg.held_layout : nullptr;
  uint32_t offset = 0;
  return ResolveStructField(
      held != nullptr ? held : CallResultStructLayout(access->lhs, ctx, arena),
      access->rhs->text, &offset);
}

Logic4Vec EvalWithReturnedAggregate(
    const Expr* expr, SimContext& ctx, Arena& arena,
    std::optional<ReturnedAggregate>& returned) {
  returned.reset();
  if (SelectsMemberOfDirectCall(expr))
    return EvalReturnedMember(expr, ctx, arena, returned);
  const StructTypeInfo* layout = nullptr;
  return EvalCallKeepingLayout(expr, ctx, arena, returned, layout);
}

Logic4Vec EvalWithReturnedTag(const Expr* expr, SimContext& ctx, Arena& arena,
                              std::string& tag, uint32_t context_width) {
  tag.clear();
  if (expr == nullptr || expr->kind != ExprKind::kCall)
    return EvalExpr(expr, ctx, arena, context_width);
  auto& reg = Register();
  ++reg.evaluations;
  reg.completed.tag.clear();
  Logic4Vec value = EvalExpr(expr, ctx, arena, context_width);
  --reg.evaluations;
  tag = std::move(reg.completed.tag);
  reg.completed.tag.clear();
  return value;
}

static const StructTypeInfo* DescendToMember(const StructTypeInfo& layout,
                                             std::string_view seg,
                                             std::string& key,
                                             SimContext& ctx) {
  if (layout.is_union) {
    std::string_view tag = ctx.GetVariableTag(key);
    if (!tag.empty() && tag != seg) return nullptr;
  }
  const StructFieldInfo* field = FindStructField(&layout, seg);
  if (field == nullptr) return nullptr;
  key += '.';
  key += seg;
  return field->nested;
}

bool TaggedUnionMemberKey(const Expr* lhs, SimContext& ctx, std::string& key) {
  if (lhs->kind != ExprKind::kMemberAccess || lhs->is_scope_resolution)
    return false;
  std::string name;
  BuildLhsName(lhs, name);
  size_t dot = MemberPathSplit(name, ctx);
  if (dot == std::string::npos) return false;
  std::string_view base = std::string_view(name).substr(0, dot);
  std::string_view path = std::string_view(name).substr(dot + 1);
  const StructTypeInfo* layout = StructLayoutOfName(base, ctx);
  key = TagKeyOfName(base, ctx);
  while (layout != nullptr) {
    size_t seg_end = path.find('.');
    layout = DescendToMember(*layout, path.substr(0, seg_end), key, ctx);
    if (seg_end == std::string_view::npos)
      return layout != nullptr && layout->is_union;
    path = path.substr(seg_end + 1);
  }
  return false;
}

bool ElementTagKey(const Expr* select, SimContext& ctx, Arena& arena,
                   std::string& key) {
  if (select->kind != ExprKind::kSelect || select->base == nullptr ||
      select->base->kind != ExprKind::kIdentifier || select->index == nullptr ||
      select->index_end != nullptr) {
    return false;
  }
  Logic4Vec index = EvalExpr(select->index, ctx, arena);
  if (!index.IsKnown()) return false;
  key = TagKeyOfName(select->base->text, ctx) + "[" +
        std::to_string(index.ToUint64()) + "]";
  return true;
}

static bool TaggedTargetKey(const Expr* lhs, SimContext& ctx, Arena& arena,
                            std::string& key) {
  if (lhs->kind == ExprKind::kSelect)
    return ElementTagKey(lhs, ctx, arena, key);
  return TaggedUnionMemberKey(lhs, ctx, key);
}

static bool RhsCarriesTag(const Stmt* stmt) {
  return stmt->rhs->kind == ExprKind::kCall ||
         (stmt->rhs->kind == ExprKind::kTagged && stmt->rhs->rhs != nullptr);
}

const Expr* TaggedElementTarget(const Stmt* stmt) {
  if (stmt->lhs == nullptr || stmt->rhs == nullptr ||
      stmt->lhs->kind != ExprKind::kSelect || !RhsCarriesTag(stmt))
    return nullptr;
  return stmt->lhs;
}

static Logic4Vec EvalRhsForTaggedMember(const Stmt* stmt, SimContext& ctx,
                                        Arena& arena) {
  bool is_call = stmt->rhs->kind == ExprKind::kCall;
  bool is_tagged = !is_call && RhsCarriesTag(stmt);
  std::string key;
  if ((!is_call && !is_tagged) || !TaggedTargetKey(stmt->lhs, ctx, arena, key))
    return EvalRhsWithStructContext(stmt, ctx, arena);
  std::string tag;
  Logic4Vec value =
      is_call ? EvalWithReturnedTag(stmt->rhs, ctx, arena, tag,
                                    LhsContextWidth(stmt->lhs, ctx, arena))
              : EvalRhsWithStructContext(stmt, ctx, arena);
  if (is_tagged) tag = std::string(stmt->rhs->rhs->text);
  if (!tag.empty()) ctx.SetVariableTag(*arena.Create<std::string>(key), tag);
  return value;
}

Logic4Vec EvalRhsCarryingReturnedTag(const Stmt* stmt, SimContext& ctx,
                                     Arena& arena) {
  if (stmt->rhs == nullptr) return EvalRhsWithStructContext(stmt, ctx, arena);
  if (stmt->lhs->kind == ExprKind::kStreamingConcat)
    return PackBitStreamOperand(stmt->rhs, ctx, arena);
  if (stmt->lhs->kind == ExprKind::kMemberAccess ||
      stmt->lhs->kind == ExprKind::kSelect)
    return EvalRhsForTaggedMember(stmt, ctx, arena);
  if (stmt->rhs->kind != ExprKind::kCall ||
      stmt->lhs->kind != ExprKind::kIdentifier) {
    return EvalRhsWithStructContext(stmt, ctx, arena);
  }
  std::string tag;
  Logic4Vec value = EvalWithReturnedTag(stmt->rhs, ctx, arena, tag,
                                        LhsContextWidth(stmt->lhs, ctx, arena));
  if (tag.empty()) return value;
  const StructTypeInfo* layout = StructLayoutOfName(stmt->lhs->text, ctx);
  if (layout == nullptr || !layout->is_union) return value;
  ctx.SetVariableTag(
      *arena.Create<std::string>(TagKeyOfName(stmt->lhs->text, ctx)), tag);
  return value;
}

struct CallResultAssign {
  const Stmt* stmt;
  SimContext& ctx;
  Arena& arena;
};

static void CopyReturnedToQueue(const ReturnedAggregate& returned,
                                QueueObject* q, ClassObject* owner,
                                const CallResultAssign& a) {
  if (FillRowsFromLeaves(q, returned.dim_sizes, returned.elements, a.arena)) {
    AnnounceQueueChange(a.stmt->lhs, owner, a.ctx);
    return;
  }
  q->elements.clear();
  for (const Logic4Vec& e : returned.elements)
    q->elements.push_back(
        OwnRhsWords(ResizeToWidth(e, q->elem_width, a.arena), a.arena));
  q->AssignFreshIds();
  ++q->generation;
  AnnounceQueueChange(a.stmt->lhs, owner, a.ctx);
}

static void CopyReturnedToArray(const std::vector<Logic4Vec>& elements,
                                const ArrayInfo& dst,
                                const CallResultAssign& a) {
  const Stmt* stmt = a.stmt;
  SimContext& ctx = a.ctx;
  Arena& arena = a.arena;
  std::string_view name = stmt->lhs->text;
  const uint32_t kCount = ArrayElementCount(dst);
  if (elements.size() != kCount) {
    ctx.GetDiag().Error(stmt->range.start,
                        "array size mismatch in assignment to fixed-size array",
                        Subclause("7.6"));
    return;
  }
  for (uint32_t i = 0; i < kCount; ++i) {
    Variable* elem =
        ctx.FindVariable(std::string(name) + ArrayElementSuffixAt(dst, i));
    if (elem == nullptr) continue;
    elem->value =
        OwnRhsWords(ResizeToWidth(elements[i], dst.elem_width, arena), arena);
    elem->NotifyWatchers();
  }
}

namespace {

struct CallResultSelect {
  const Expr* call = nullptr;
  const Expr* index = nullptr;
};

std::optional<CallResultSelect> CallResultSelectOf(const Expr* expr) {
  if (expr->kind != ExprKind::kSelect || expr->index_end != nullptr ||
      expr->base->kind != ExprKind::kCall)
    return std::nullopt;
  return CallResultSelect{expr->base, expr->index};
}

bool ReturnsRows(const CallResultSelect& select, SimContext& ctx,
                 Arena& arena) {
  const ModuleItem* func = CalledSubroutine(select.call, ctx, arena);
  return func != nullptr && func->return_array_dims.size() > 1;
}

struct ReturnedRows {
  size_t start = 0;
  size_t count = 1;
  bool in_range = true;
};

ReturnedRows RowsAtIndex(const ReturnedAggregate& returned,
                         const CallResultSelect& select, SimContext& ctx,
                         Arena& arena) {
  ReturnedRows rows;
  for (size_t m = 0; m < returned.dim_sizes.size(); ++m) {
    const int64_t kSize = returned.dim_sizes[m];
    if (m > 0) {
      rows.count *= static_cast<size_t>(kSize);
      continue;
    }
    const Logic4Vec kIndex = EvalExpr(select.index, ctx, arena);
    const int64_t kLo = returned.dim_los[m];
    const auto kAt = static_cast<int64_t>(kIndex.ToUint64());
    const int64_t kPos =
        returned.dim_descending[m] ? kLo + kSize - 1 - kAt : kAt - kLo;
    if (!kIndex.IsKnown() || kPos < 0 || kPos >= kSize) rows.in_range = false;
    rows.start =
        rows.start * static_cast<size_t>(kSize) + static_cast<size_t>(kPos);
  }
  rows.start *= rows.count;
  return rows;
}

std::vector<Logic4Vec> ElementsOfRows(const ReturnedAggregate& returned,
                                      const CallResultSelect& select,
                                      SimContext& ctx, Arena& arena) {
  const size_t kSize = returned.elements.size();
  const ReturnedRows kRows = RowsAtIndex(returned, select, ctx, arena);
  const size_t kFirst = kRows.in_range ? std::min(kRows.start, kSize) : kSize;
  const size_t kLast = std::min(kFirst + kRows.count, kSize);
  std::vector<Logic4Vec> out(
      returned.elements.begin() + static_cast<std::ptrdiff_t>(kFirst),
      returned.elements.begin() + static_cast<std::ptrdiff_t>(kLast));
  out.resize(kRows.count, ElementOfReturnedAggregate(returned, -1, arena));
  return out;
}

std::optional<CallResultSelect> CallResultRowOf(const Expr* rhs,
                                                SimContext& ctx, Arena& arena) {
  std::optional<CallResultSelect> select = CallResultSelectOf(rhs);
  if (!select || !ReturnsRows(*select, ctx, arena)) return std::nullopt;
  return select;
}

Logic4Vec EvalCallResultRow(const CallResultSelect& select, SimContext& ctx,
                            Arena& arena,
                            std::optional<ReturnedAggregate>& returned) {
  Logic4Vec value =
      EvalWithReturnedAggregate(select.call, ctx, arena, returned);
  const ReturnedAggregate kWhole = returned.value_or(ReturnedAggregate{});
  returned.emplace();
  returned->elem_width = kWhole.elem_width;
  returned->is_4state = kWhole.is_4state;
  returned->elements = ElementsOfRows(kWhole, select, ctx, arena);
  return value;
}

bool TryCallResultAssocAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  ClassObject* owner = nullptr;
  AssocArrayObject* dst = FindAssocArrayOfBase(stmt->lhs, ctx, arena, &owner);
  if (dst == nullptr) return false;
  std::optional<ReturnedAggregate> returned;
  EvalWithReturnedAggregate(stmt->rhs, ctx, arena, returned);
  const AssocArrayObject& src = *returned.value_or(ReturnedAggregate{}).assoc;
  ReplaceAssocContents({.base = stmt->lhs, .array = dst, .owner = owner}, src,
                       ctx);
  return true;
}

const AssocArrayObject* ReturnedMemberAssoc(const Expr* access, SimContext& ctx,
                                            Arena& arena) {
  const Expr* call = access->lhs;
  const std::string_view kName = access->rhs->text;
  const StructTypeInfo* layout = nullptr;
  const Logic4Vec kWhole = EvalCallWithLayout(call, ctx, arena, layout);
  if (layout != nullptr) {
    const StructFieldInfo& field = *FindStructField(layout, kName);
    const Logic4Vec kBits =
        ExtractBitField(arena, kWhole, field.bit_offset, field.width);
    return AggregateOfMemberBits(field, kBits, ctx, arena).assoc;
  }
  ClassObject* obj = ctx.GetClassObject(kWhole.ToUint64());
  const ClassTypeInfo* from =
      obj != nullptr
          ? obj->type
          : ctx.FindClassType(
                CalledSubroutine(call, ctx, arena)->return_type.type_name);
  const AssocArrayObject* found = ClassAssocProperty(obj, from, kName, ctx);
  if (found == nullptr) {
    ctx.GetDiag().Error(
        access->range.start,
        "property '" + std::string(kName) + "' read through a null handle",
        Subclause("8.4"));
  }
  return found;
}

bool TryCallResultMemberAssocAssign(const Stmt* stmt, SimContext& ctx,
                                    Arena& arena) {
  ClassObject* owner = nullptr;
  AssocArrayObject* dst = FindAssocArrayOfBase(stmt->lhs, ctx, arena, &owner);
  if (dst == nullptr) return false;
  const AssocArrayObject* src = ReturnedMemberAssoc(stmt->rhs, ctx, arena);
  if (src == nullptr) return true;
  ReplaceAssocContents({.base = stmt->lhs, .array = dst, .owner = owner}, *src,
                       ctx);
  return true;
}

}  // namespace

static bool AssignCallResultTo(const Stmt* stmt,
                               const std::optional<CallResultSelect>& row,
                               SimContext& ctx, Arena& arena) {
  ClassObject* owner = nullptr;
  QueueObject* q = FindQueueOfBase(stmt->lhs, ctx, arena, &owner);
  const ArrayInfo* dst =
      q == nullptr ? ctx.FindArrayInfo(stmt->lhs->text) : nullptr;
  if (q == nullptr && (dst == nullptr || dst->is_dynamic || dst->is_queue))
    return false;
  std::optional<ReturnedAggregate> returned;
  Logic4Vec value =
      row ? EvalCallResultRow(*row, ctx, arena, returned)
          : EvalWithReturnedAggregate(stmt->rhs, ctx, arena, returned);
  if (!returned && q != nullptr) {
    returned.emplace();
    returned->elements.push_back(value);
  }
  if (!returned) {
    ApplyGenericBlockingAssign(stmt, value, ctx, arena);
    return true;
  }
  CallResultAssign target{stmt, ctx, arena};
  if (q != nullptr) {
    CopyReturnedToQueue(*returned, q, owner, target);
  } else {
    CopyReturnedToArray(returned->elements, *dst, target);
  }
  return true;
}

bool TryCallResultArrayAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (stmt->rhs == nullptr || stmt->lhs->kind != ExprKind::kIdentifier)
    return false;
  const std::optional<CallResultSelect> kRow =
      CallResultRowOf(stmt->rhs, ctx, arena);
  if (kRow) return AssignCallResultTo(stmt, kRow, ctx, arena);
  const bool kMember = SelectsMemberOfDirectCall(stmt->rhs);
  const Expr* call = kMember ? stmt->rhs->lhs : stmt->rhs;
  if (call->kind != ExprKind::kCall) return false;
  if (!kMember && PopsQueueOfArrays(call, ctx, arena))
    return AssignCallResultTo(stmt, kRow, ctx, arena);
  if (!CallsDeclaredSubroutine(call, ctx, arena)) return false;
  if (kMember ? TryCallResultMemberAssocAssign(stmt, ctx, arena)
              : TryCallResultAssocAssign(stmt, ctx, arena)) {
    return true;
  }
  return AssignCallResultTo(stmt, kRow, ctx, arena);
}

Logic4Vec ElementOfReturnedAggregate(const ReturnedAggregate& returned,
                                     int64_t idx, Arena& arena) {
  auto size = static_cast<int64_t>(returned.elements.size());
  int64_t lo = returned.lo;
  int64_t pos = returned.is_descending ? lo + size - 1 - idx : idx - lo;
  if (pos < 0 || pos >= size) {
    return returned.is_4state ? MakeAllX(arena, returned.elem_width)
                              : MakeLogic4VecVal(arena, returned.elem_width, 0);
  }
  return returned.elements[static_cast<size_t>(pos)];
}

Logic4Vec ElementOfReturnedSelect(const ReturnedAggregate& returned,
                                  const Expr* select, const Logic4Vec& index,
                                  SimContext& ctx, Arena& arena) {
  if (returned.assoc != nullptr) {
    const Expr* base = select->base;
    const std::string_view kName = base->kind == ExprKind::kCall
                                       ? std::string_view(base->callee)
                                       : std::string_view(base->rhs->text);
    return ReadAssocElement(*returned.assoc, {select, index, kName}, ctx,
                            arena);
  }
  return ElementOfReturnedAggregate(returned, SelectBoundValue(index), arena);
}

bool TryEvalCallResultMember(const Expr* expr, SimContext& ctx, Arena& arena,
                             Logic4Vec& out) {
  if (expr != nullptr && expr->kind == ExprKind::kMemberAccess &&
      TryElementOfCallResultMember(expr, ctx, arena, out))
    return true;
  if (!SelectsMemberOfCallResult(expr)) return false;
  std::optional<ReturnedAggregate> returned;
  const StructTypeInfo* layout = nullptr;
  Logic4Vec value =
      EvalCallKeepingLayout(expr->lhs, ctx, arena, returned, layout);
  if (layout == nullptr) layout = CallResultStructLayout(expr->lhs, ctx, arena);
  if (ReadLayoutMember(layout, expr, value, arena, out)) return true;
  ClassObject* obj = ctx.GetClassObject(value.ToUint64());
  if (obj == nullptr) return TryReadDeclaredStatic(expr, ctx, out);
  out = obj->GetProperty(expr->rhs->text, arena);
  if (PropertyIsString(obj->type, expr->rhs->text, ctx)) out.is_string = true;
  return true;
}

bool TryEvalReturnedValueMethod(const Expr* call, SimContext& ctx, Arena& arena,
                                Logic4Vec& out) {
  std::optional<ReturnedAggregate> returned;
  Logic4Vec value =
      EvalWithReturnedAggregate(call->lhs->lhs, ctx, arena, returned);
  if (!value.is_string) return false;
  return TryEvalStringMethodOnValue(value, call, ctx, arena, out);
}

static bool TryReadLocatorAsAValue(const Expr* call, SimContext& ctx,
                                   Arena& arena, Logic4Vec& out) {
  std::vector<Logic4Vec> elements;
  if (!TryCollectLocatorResult(call, ctx, arena, elements)) return false;
  out = MakeLogic4VecVal(arena, 32, 0);
  return true;
}

bool TryEvalCallResultMethodCall(const Expr* expr, SimContext& ctx,
                                 Arena& arena, Logic4Vec& out) {
  if (expr == nullptr || expr->kind != ExprKind::kCall ||
      !SelectsMemberOfCallResult(expr->lhs)) {
    return false;
  }
  const Expr* access = expr->lhs;
  std::optional<ReturnedAggregate> returned;
  Logic4Vec handle =
      EvalWithReturnedAggregate(access->lhs, ctx, arena, returned);
  if (returned) return false;
  if (handle.is_string &&
      TryEvalStringMethodOnValue(handle, expr, ctx, arena, out)) {
    return true;
  }
  if (TryEvalCovergroupMethodOnHandle(handle, expr, ctx, arena, out)) {
    return true;
  }
  InstanceMethodInfo info;
  info.obj = ctx.GetClassObject(handle.ToUint64());
  if (info.obj == nullptr) {
    if (TryReadLocatorAsAValue(expr, ctx, arena, out)) return true;
    ReportNullHandleCall(access->rhs->text, access->rhs->range.start, ctx);
    return false;
  }
  info.method = ResolveMethodOnObject(info.obj, access->rhs->text, &info.owner);
  if (info.method == nullptr) return false;
  out = RunInstanceMethod(info, expr, ctx, arena);
  return true;
}

}  // namespace delta
