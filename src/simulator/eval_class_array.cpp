#include "simulator/eval_class_array.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "simulator/array_value_receiver.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/dyn_struct_member.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_internal.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

std::string ClassArrayElementKey(std::string_view name, int64_t index) {
  return std::string(name) + "[" + std::to_string(index) + "]";
}

void DropDroppedElementModes(std::unordered_map<std::string, bool>& modes,
                             std::string_view member, int64_t size) {
  const std::string kPrefix = std::string(member) + "[";
  std::erase_if(modes, [&](const auto& entry) {
    return entry.first.starts_with(kPrefix) &&
           std::strtoll(entry.first.c_str() + kPrefix.size(), nullptr, 10) >=
               size;
  });
}

std::string ClassArraySizeKey(std::string_view name) {
  return std::string(name) + ".size";
}

static std::string_view HeldPath(const ClassArrayRef& ref) {
  return ref.path.empty() ? ref.prop->name : std::string_view(ref.path);
}

void NameHiddenArray(ClassArrayRef& ref) {
  if (ref.obj == nullptr || ref.static_owner != nullptr) return;
  const std::string_view kName = ref.prop->name;
  std::string held = ref.obj->SlotName(kName, ref.level);
  if (held == kName) return;
  ref.scope_size = held.size() - kName.size();
  ref.path = std::move(held);
}

std::string ClassArrayRefElementKey(const ClassArrayRef& ref, int64_t index) {
  return ClassArrayElementKey(HeldPath(ref), index);
}

bool ClassArrayHoldsSubarrays(const ClassArrayRef& ref) {
  return ref.dim + 1 < ref.prop->dim_sizes.size();
}

const ClassTypeInfo::PropertyInfo* FindClassArrayProperty(
    const ClassTypeInfo* type, std::string_view name) {
  for (const auto* t = type; t != nullptr; t = t->parent) {
    for (const auto& prop : t->properties) {
      if (prop.name != name) continue;
      return prop.IsArray() || prop.dim_sizes.size() >= 2 ? &prop : nullptr;
    }
  }
  return nullptr;
}

uint32_t ClassArraySize(const ClassObject* obj, const ClassTypeInfo* level,
                        const ClassTypeInfo::PropertyInfo& prop) {
  if (!prop.is_dynamic) return prop.array_size;
  auto it =
      obj->properties.find(ClassArraySizeKey(obj->SlotName(prop.name, level)));
  if (it == obj->properties.end()) return 0;
  return static_cast<uint32_t>(it->second.ToUint64());
}

bool ClassArrayDimensionDescends(const ClassArrayRef& ref) {
  const std::vector<bool>& directions = ref.prop->dim_descending;
  return ref.dim < directions.size() ? directions[ref.dim]
                                     : ref.prop->array_descending;
}

namespace {

const Logic4Vec* FindSlot(const ClassArrayRef& ref, const std::string& key) {
  if (ref.static_owner != nullptr) {
    auto it = ref.static_owner->static_properties.find(key);
    return it != ref.static_owner->static_properties.end() ? &it->second
                                                           : nullptr;
  }
  auto it = ref.obj->properties.find(key);
  return it != ref.obj->properties.end() ? &it->second : nullptr;
}

void SetSlot(const ClassArrayRef& ref, const std::string& key,
             const Logic4Vec& value, SimContext& ctx) {
  if (ref.static_owner != nullptr) {
    ref.static_owner->static_properties[key] = value;
    ref.static_owner->NotifyStaticWatchers();
    return;
  }
  ref.obj->SetProperty(key, value);
  ctx.NotifyClassHandleWatchers(ref.obj->handle);
}

ClassObject* ArraySideObject(const Expr* side, SimContext& ctx, Arena& arena) {
  if (NamesAnInstance(side, ctx) || IsUnnamedArray(side, ctx)) return nullptr;
  if (NamesTheRunningObject(side)) return ctx.CurrentThis();
  return ctx.GetClassObject(EvalExpr(side, ctx, arena).ToUint64());
}

Logic4Vec ElementDefault(const ClassTypeInfo::PropertyInfo& prop,
                         Arena& arena) {
  return prop.is_4state ? MakeAllX(arena, prop.width)
                        : MakeLogic4VecVal(arena, prop.width, 0);
}

ClassArrayRef MakeRef(ClassObject* obj, const ClassTypeInfo* type,
                      const ClassTypeInfo::PropertyInfo* prop, bool bare) {
  if (obj != nullptr) prop = obj->BoundProperty(prop);
  ClassArrayRef ref{obj, prop, bare, prop->array_size,
                    prop->is_dynamic ? 0 : prop->array_lo};
  ref.level = type;
  if (prop->is_static)
    ref.static_owner = type->StaticPropertyDeclarer(prop->name);
  if (ref.static_owner == nullptr && obj == nullptr) {
    ref.static_owner = type;
  }
  NameHiddenArray(ref);
  if (prop->is_dynamic) {
    const Logic4Vec* count = FindSlot(ref, ClassArraySizeKey(HeldPath(ref)));
    ref.size = count != nullptr ? static_cast<uint32_t>(count->ToUint64()) : 0;
  }
  if (prop->dim_sizes.size() >= 2) {
    ref.size = prop->dim_sizes[0];
    ref.lo = prop->dim_los[0];
  }
  return ref;
}

const Expr* CallReceiver(const Expr* expr, std::string_view& method) {
  if (expr == nullptr || expr->kind != ExprKind::kCall || expr->lhs == nullptr)
    return nullptr;
  const Expr* access = expr->lhs;
  if (access->kind != ExprKind::kMemberAccess || access->is_scope_resolution ||
      access->lhs == nullptr || access->rhs == nullptr ||
      access->rhs->kind != ExprKind::kIdentifier) {
    return nullptr;
  }
  method = access->rhs->text;
  return access->lhs;
}

bool IsOrderingMethod(std::string_view method) {
  return method == "sort" || method == "rsort" || method == "reverse" ||
         method == "shuffle";
}

int64_t IndexFromLeft(const ClassArrayRef& ref, uint32_t i) {
  return ClassArrayDimensionDescends(ref)
             ? ref.lo + static_cast<int64_t>(ref.size) - 1 - i
             : ref.lo + i;
}

Logic4Vec WithValue(const Expr* expr, const Logic4Vec& elem, int64_t index,
                    SimContext& ctx, Arena& arena) {
  if (expr->with_expr == nullptr) return elem;
  IterNames names = ExtractIterNames(expr);
  ctx.PushScope();
  BindElementIterator(names.iter_name, elem, ctx);
  ctx.CreateLocalVariable(names.idx_var_name, 32)->value =
      MakeLogic4VecVal(arena, 32, static_cast<uint64_t>(index));
  Logic4Vec value = EvalExpr(expr->with_expr, ctx, arena);
  ctx.PopScope();
  return value;
}

std::vector<Logic4Vec> SortKeys(const Expr* expr, const ClassArrayRef& ref,
                                const std::vector<Logic4Vec>& elems,
                                SimContext& ctx, Arena& arena) {
  std::vector<Logic4Vec> keys;
  keys.reserve(elems.size());
  for (uint32_t i = 0; i < elems.size(); ++i)
    keys.push_back(
        WithValue(expr, elems[i], IndexFromLeft(ref, i), ctx, arena));
  return keys;
}

std::vector<size_t> SortOrder(const std::vector<Logic4Vec>& keys,
                              bool ascending) {
  auto before = [&](size_t a, size_t b) {
    return OrdersBefore(keys[a], keys[b], keys[a].is_signed);
  };
  std::vector<size_t> order(keys.size());
  std::iota(order.begin(), order.end(), 0);
  std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
    return ascending ? before(a, b) : before(b, a);
  });
  return order;
}

bool OrderClassArray(const Expr* expr, const ClassArrayRef& ref,
                     std::string_view method, SimContext& ctx, Arena& arena) {
  std::vector<Logic4Vec> elems;
  elems.reserve(ref.size);
  for (uint32_t i = 0; i < ref.size; ++i) {
    elems.push_back(
        ReadClassArrayElement(ref, IndexFromLeft(ref, i), ctx, arena));
    elems.back().is_signed = ref.prop->is_signed;
  }
  std::vector<size_t> order(elems.size());
  std::iota(order.begin(), order.end(), 0);
  if (method == "reverse") {
    std::reverse(order.begin(), order.end());
  } else if (method == "shuffle") {
    for (size_t i = order.size(); i > 1; --i)
      std::swap(order[i - 1], order[ctx.Urandom32() % i]);
  } else {
    order = SortOrder(SortKeys(expr, ref, elems, ctx, arena), method == "sort");
  }
  for (uint32_t i = 0; i < elems.size(); ++i) {
    StoreClassArrayElement(ref, IndexFromLeft(ref, i), elems[order[i]], ctx,
                           arena);
  }
  return true;
}

ClassArrayRef SubarrayAt(const ClassArrayRef& ref, int64_t index) {
  ClassArrayRef sub = ref;
  sub.path = ClassArrayRefElementKey(ref, index);
  sub.dim = ref.dim + 1;
  sub.lo = ref.prop->dim_los[sub.dim];
  sub.size = ref.prop->dim_sizes[sub.dim];
  return sub;
}

struct ClassArrayLeaf {
  ClassArrayRef ref;
  int64_t index;
  std::string name;
};

void CollectLeaves(const ClassArrayRef& ref, const std::string& name,
                   std::vector<ClassArrayLeaf>& out) {
  for (uint32_t i = 0; i < ref.size; ++i) {
    int64_t index = ref.lo + i;
    std::string child = name + "[" + std::to_string(index) + "]";
    if (ClassArrayHoldsSubarrays(ref)) {
      CollectLeaves(SubarrayAt(ref, index), child, out);
    } else {
      out.push_back({ref, index, std::move(child)});
    }
  }
}

void StoreNestedClassArrayPattern(const ClassArrayRef& dst, const Expr* rhs,
                                  SimContext& ctx, Arena& arena) {
  const ClassTypeInfo::PropertyInfo& prop = *dst.prop;
  const auto kFrom = static_cast<std::ptrdiff_t>(dst.dim);
  ArrayInfo shape;
  shape.dim_los.assign(prop.dim_los.begin() + kFrom, prop.dim_los.end());
  shape.dim_sizes.assign(prop.dim_sizes.begin() + kFrom, prop.dim_sizes.end());
  shape.dim_descending.assign(shape.dim_sizes.size(), false);
  for (size_t d = 0; d < shape.dim_descending.size(); ++d) {
    size_t at = dst.dim + d;
    shape.dim_descending[d] =
        at < prop.dim_descending.size() && prop.dim_descending[at];
  }
  shape.lo = shape.dim_los[0];
  shape.size = shape.dim_sizes[0];
  shape.elem_width = prop.width;
  shape.is_4state = prop.is_4state;
  std::vector<ClassArrayLeaf> leaves;
  CollectLeaves(dst, "$pattern", leaves);
  ctx.PushScope();
  for (const ClassArrayLeaf& leaf : leaves) {
    Variable* scratch = ctx.CreateLocalVariable(
        *arena.Create<std::string>(leaf.name), prop.width, prop.is_signed);
    scratch->is_string = prop.is_string;
    scratch->is_real = prop.is_real;
  }
  DistributePatternToArray("$pattern", shape, rhs, ctx, arena);
  for (const ClassArrayLeaf& leaf : leaves) {
    StoreClassArrayElement(leaf.ref, leaf.index,
                           ctx.FindVariable(leaf.name)->value, ctx, arena);
  }
  ctx.PopScope();
}

}  // namespace

ClassArrayRef ClassArrayOfObject(ClassObject* obj, const ClassTypeInfo* level,
                                 const ClassTypeInfo::PropertyInfo* prop) {
  return MakeRef(obj, level, prop, false);
}

static bool LocalHoldsName(std::string_view name, SimContext& ctx) {
  return ctx.FindLocalVariable(name) != nullptr ||
         ctx.FindQueue(name) != nullptr ||
         ctx.FindAssocArray(name) != nullptr ||
         ctx.FindArrayInfo(name) != nullptr;
}

const ClassTypeInfo* BareNamePropertyClass(const Expr* name, SimContext& ctx) {
  if (LocalHoldsName(name->text, ctx)) return nullptr;
  const ClassObject* self = ctx.CurrentThis();
  const ClassTypeInfo* running = ctx.CurrentMethodClass();
  return self != nullptr ? self->LevelRunning(running) : running;
}

bool NamesOwnArrayProperty(const Expr* base, SimContext& ctx) {
  return base->kind == ExprKind::kIdentifier && ctx.CurrentThis() != nullptr &&
         FindClassArrayProperty(BareNamePropertyClass(base, ctx), base->text) !=
             nullptr;
}

bool SelectsOwnProperty(const Expr* target, SimContext& ctx) {
  const Expr* root = target;
  while (root->kind == ExprKind::kSelect) root = root->base;
  return root->kind == ExprKind::kIdentifier && root->scope_prefix.empty() &&
         ctx.MethodPropertyHides(root->text) &&
         !LocalHoldsName(root->text, ctx);
}

static bool ResolveBareClassArray(const Expr* base, SimContext& ctx,
                                  ClassArrayRef& out) {
  ClassObject* self = ctx.CurrentThis();
  const ClassTypeInfo* type = BareNamePropertyClass(base, ctx);
  if (type == nullptr) return false;
  const auto* prop = FindClassArrayProperty(type, base->text);
  if (prop == nullptr || (self == nullptr && !prop->is_static)) return false;
  out = MakeRef(self, type, prop, true);
  if (auto* size = ctx.FindLocalVariable(ClassArraySizeKey(base->text)))
    out.size = static_cast<uint32_t>(size->value.ToUint64());
  return true;
}

const ClassTypeInfo* ClassOfScopePrefix(const Expr* prefix, SimContext& ctx,
                                        Arena& arena) {
  const ClassTypeInfo* cls = ScopeNamedSpecialization(prefix, ctx, arena);
  return cls != nullptr ? cls
                        : ctx.FindClassType(ScopedClassKey(prefix, arena));
}

static bool ResolveScopedClassArray(const Expr* base, SimContext& ctx,
                                    Arena& arena, ClassArrayRef& out) {
  const ClassTypeInfo* cls = ClassOfScopePrefix(base->lhs, ctx, arena);
  if (cls == nullptr) return false;
  const auto* prop = FindClassArrayProperty(cls, base->rhs->text);
  if (prop == nullptr || !prop->is_static) return false;
  out = MakeRef(nullptr, cls, prop, false);
  return true;
}

static bool HoldsSubarray(const ClassArrayRef& ref, const Logic4Vec& index) {
  const auto kLow = static_cast<int32_t>(ref.lo);
  const int64_t kIndex = SelectBoundValue(index);
  return ref.exists && !HasUnknownBits(index) && kIndex >= kLow &&
         kIndex < kLow + int64_t{ref.size};
}

static bool ResolveClassSubarray(const Expr* sel, SimContext& ctx, Arena& arena,
                                 ClassArrayRef& out) {
  if (sel->index == nullptr || sel->index_end != nullptr) return false;
  ClassArrayRef outer;
  if (!ResolveClassArray(sel->base, ctx, arena, outer) ||
      !ClassArrayHoldsSubarrays(outer)) {
    return false;
  }
  const Logic4Vec kIdx = EvalExpr(sel->index, ctx, arena);
  out = SubarrayAt(outer, static_cast<int64_t>(kIdx.ToUint64()));
  out.exists = HoldsSubarray(outer, kIdx);
  return true;
}

static bool ResolveNullHandleClassArray(const Expr* base, SimContext& ctx,
                                        ClassArrayRef& out) {
  const ClassTypeInfo* cls = DeclaredClassOfHandle(base->lhs, ctx);
  if (cls == nullptr) return false;
  const auto* prop = FindClassArrayProperty(cls, base->rhs->text);
  if (prop == nullptr || !prop->is_static) return false;
  out = MakeRef(nullptr, cls, prop, false);
  return true;
}

bool ResolveClassArray(const Expr* base, SimContext& ctx, Arena& arena,
                       ClassArrayRef& out) {
  if (base == nullptr) return false;
  if (base->kind == ExprKind::kIdentifier)
    return ResolveBareClassArray(base, ctx, out);
  if (base->kind == ExprKind::kSelect)
    return ResolveClassSubarray(base, ctx, arena, out);
  if (base->kind != ExprKind::kMemberAccess || base->lhs == nullptr ||
      base->rhs == nullptr || base->rhs->kind != ExprKind::kIdentifier) {
    return false;
  }
  if (base->is_scope_resolution)
    return ResolveScopedClassArray(base, ctx, arena, out);
  ClassObject* obj = ArraySideObject(base->lhs, ctx, arena);
  if (obj == nullptr) return ResolveNullHandleClassArray(base, ctx, out);
  const ClassTypeInfo* type = ClassSearchedThrough(base, *obj, ctx);
  const auto* prop = FindClassArrayProperty(type, base->rhs->text);
  if (prop == nullptr) return false;
  out = MakeRef(obj, type, prop, false);
  return true;
}

static Logic4Vec NewEventElement(SimContext& ctx, Arena& arena) {
  return MakeLogic4VecVal(arena, kEventMemberHandleWidth, NewMemberEvent(ctx));
}

void StartElementsAsEvents(const ClassArrayRef& ref, SimContext& ctx,
                           Arena& arena) {
  std::vector<ClassArrayLeaf> leaves;
  CollectLeaves(ref, "", leaves);
  for (const ClassArrayLeaf& leaf : leaves) {
    StoreClassArrayElement(leaf.ref, leaf.index, NewEventElement(ctx, arena),
                           ctx, arena);
  }
}

void ResizeClassArray(const ClassArrayRef& ref, uint32_t size, SimContext& ctx,
                      Arena& arena) {
  for (uint32_t i = 0; i < size; ++i) {
    SetSlot(ref, ClassArrayRefElementKey(ref, i),
            ref.prop->holds_events ? NewEventElement(ctx, arena)
                                   : ElementDefault(*ref.prop, arena),
            ctx);
  }
  SetSlot(ref, ClassArraySizeKey(HeldPath(ref)),
          MakeLogic4VecVal(arena, 32, size), ctx);
}

static Logic4Vec HeldClassArrayElement(const ClassArrayRef& ref, int64_t index,
                                       SimContext& ctx, Arena& arena) {
  if (!ref.Holds(index)) return ElementDefault(*ref.prop, arena);
  std::string key = ClassArrayRefElementKey(ref, index);
  if (ref.bare) {
    const std::string_view kWritten =
        std::string_view(key).substr(ref.scope_size);
    if (auto* local = ctx.FindLocalVariable(kWritten)) return local->value;
  }
  if (ref.static_owner != nullptr) {
    const Logic4Vec* held = FindSlot(ref, key);
    return held != nullptr ? *held : ElementDefault(*ref.prop, arena);
  }
  return ref.obj->GetProperty(key, arena);
}

Logic4Vec ReadClassArrayElement(const ClassArrayRef& ref, int64_t index,
                                SimContext& ctx, Arena& arena) {
  Logic4Vec value = HeldClassArrayElement(ref, index, ctx, arena);
  value.is_string = value.is_string || ref.prop->is_string;
  return value;
}

bool TryClassArrayElementSelect(const Expr* expr, int64_t index,
                                SimContext& ctx, Arena& arena, Logic4Vec& out) {
  if (expr->index_end != nullptr) return false;
  ClassArrayRef ref;
  if (!ResolveClassArray(expr->base, ctx, arena, ref)) return false;
  out = ReadClassArrayElement(ref, index, ctx, arena);
  return true;
}

bool TryEvalClassArrayMethodCall(const Expr* expr, SimContext& ctx,
                                 Arena& arena, Logic4Vec& out) {
  std::string_view method;
  const Expr* receiver = CallReceiver(expr, method);
  if (receiver == nullptr) return false;
  ClassArrayRef ref;
  if (!ResolveClassArray(receiver, ctx, arena, ref)) return false;
  if (method == "size") {
    out = MakeLogic4VecVal(arena, 32, ref.size);
    return true;
  }
  if (method == "delete" && ref.prop->is_dynamic) {
    ResizeClassArray(ref, 0, ctx, arena);
    out = MakeLogic4VecVal(arena, 1, 0);
    return true;
  }
  out = MakeLogic4VecVal(arena, 1, 0);
  return IsOrderingMethod(method) &&
         OrderClassArray(expr, ref, method, ctx, arena);
}

static int64_t WrittenIndex(const ClassArrayRef& ref, const Logic4Vec& index) {
  return ref.prop->dim_sizes.empty() ? SelectBoundValue(index)
                                     : static_cast<int64_t>(index.ToUint64());
}

bool TryWriteClassArrayElement(const Expr* lhs, const Logic4Vec& rhs_val,
                               SimContext& ctx, Arena& arena) {
  if (lhs == nullptr || lhs->kind != ExprKind::kSelect ||
      lhs->index_end != nullptr) {
    return false;
  }
  ClassArrayRef ref;
  if (!ResolveClassArray(lhs->base, ctx, arena, ref)) return false;
  Logic4Vec idx_val = EvalExpr(lhs->index, ctx, arena);
  if (HasUnknownBits(idx_val)) return true;
  StoreClassArrayElement(ref, WrittenIndex(ref, idx_val), rhs_val, ctx, arena);
  return true;
}

bool TryWriteClassArrayElementChar(const Expr* lhs, const Logic4Vec& rhs_val,
                                   SimContext& ctx, Arena& arena) {
  if (lhs->index_end != nullptr || lhs->base->kind != ExprKind::kSelect)
    return false;
  ClassArrayRef ref;
  if (!ResolveClassArray(lhs->base->base, ctx, arena, ref) ||
      !ref.prop->is_string || ClassArrayHoldsSubarrays(ref))
    return false;
  Logic4Vec at = EvalExpr(lhs->base->index, ctx, arena);
  Logic4Vec pos = EvalExpr(lhs->index, ctx, arena);
  auto index = static_cast<int64_t>(at.ToUint64());
  if (HasUnknownBits(at) || HasUnknownBits(pos) || !ref.Holds(index))
    return true;
  std::string text =
      Logic4VecToString(ReadClassArrayElement(ref, index, ctx, arena));
  uint64_t i = pos.ToUint64();
  const auto kByte = static_cast<char>(CharacterStoredBy(rhs_val, arena));
  if (i >= text.size() || kByte == 0) return true;
  text[i] = kByte;
  StoreClassArrayElement(ref, index, StringToLogic4Vec(arena, text), ctx,
                         arena);
  return true;
}

static const ClassTypeInfo* ClassHolding(const ClassArrayRef& ref) {
  return ref.static_owner != nullptr ? ref.static_owner : ref.level;
}

bool TryWriteClassArrayElementBits(const Expr* lhs, const Logic4Vec& rhs_val,
                                   SimContext& ctx, Arena& arena) {
  if (lhs->base->kind != ExprKind::kSelect) return false;
  ClassArrayRef ref;
  if (!ResolveClassArray(lhs->base->base, ctx, arena, ref) ||
      ref.prop->is_string || ref.prop->is_real || ClassArrayHoldsSubarrays(ref))
    return false;
  Logic4Vec at = EvalExpr(lhs->base->index, ctx, arena);
  auto index = static_cast<int64_t>(at.ToUint64());
  if (HasUnknownBits(at) || !ref.Holds(index)) return true;
  Variable element;
  element.value =
      OwnRhsWords(ReadClassArrayElement(ref, index, ctx, arena), arena);
  element.is_4state = ref.prop->is_4state;
  element.is_signed = ref.prop->is_signed;
  RecordClassNameRange(ClassHolding(ref), ref.prop->name, &element, ctx, arena);
  WriteBitSelect(&element, lhs, rhs_val, ctx, arena);
  StoreClassArrayElement(ref, index, element.value, ctx, arena);
  return true;
}

void StoreClassArrayElement(const ClassArrayRef& ref, int64_t index,
                            const Logic4Vec& value, SimContext& ctx,
                            Arena& arena) {
  if (!ref.Holds(index)) return;
  Logic4Vec stored = CoerceToObjectProperty(ref.obj, ClassHolding(ref),
                                            ref.prop->name, value, arena);
  SetSlot(ref, ClassArrayRefElementKey(ref, index), stored, ctx);
}

static bool IsArrayNew(const Expr* value) {
  return value->kind == ExprKind::kCall && value->text == "new" &&
         !value->args.empty();
}

static bool EvalArrayNewSize(const Expr* array_new, SimContext& ctx,
                             Arena& arena, uint32_t& size) {
  int64_t written = LongintValue(EvalExpr(array_new->args[0], ctx, arena));
  if (written < 0) {
    ctx.GetDiag().Error(array_new->args[0]->range.start,
                        "dynamic array new[] size is negative",
                        Subclause("7.5.1"));
    return false;
  }
  size = static_cast<uint32_t>(written);
  return true;
}

std::vector<Logic4Vec> ElementsForUnsized(
    const ClassTypeInfo::PropertyInfo& prop, const Expr* value, SimContext& ctx,
    Arena& arena) {
  QueueObject like;
  like.elem_width = prop.is_string ? 0 : prop.width;
  like.is_4state = prop.is_4state;
  like.is_signed = prop.is_signed;
  if (prop.is_string) like.element_kind = ElementKind::kString;
  if (prop.is_real) like.element_kind = ElementKind::kReal;
  return QueueAssigned(like, value, ctx, arena)->elements;
}

static void FillByArrayNew(const ClassArrayRef& dst, const Expr* array_new,
                           SimContext& ctx, Arena& arena) {
  std::vector<Logic4Vec> values;
  if (array_new->args.size() > 1)
    values = ElementsForUnsized(*dst.prop, array_new->args[1], ctx, arena);
  ResizeClassArray(dst, dst.size, ctx, arena);
  for (uint32_t i = 0; i < dst.size && i < values.size(); ++i)
    StoreClassArrayElement(dst, i, values[i], ctx, arena);
}

bool TryClassArrayNewAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  if (!IsArrayNew(stmt->rhs)) return false;
  ClassArrayRef ref;
  if (!ResolveClassArray(stmt->lhs, ctx, arena, ref) || !ref.prop->is_dynamic)
    return false;
  if (!EvalArrayNewSize(stmt->rhs, ctx, arena, ref.size)) return true;
  FillByArrayNew(ref, stmt->rhs, ctx, arena);
  DropDroppedElementModes(ref.static_owner != nullptr
                              ? ref.static_owner->static_rand_active
                              : ref.obj->rand_active,
                          ref.prop->name, ref.size);
  return true;
}

static void LeafSlotsFromLeft(const ClassArrayRef& ref,
                              std::vector<ClassArrayLeaf>& out) {
  for (uint32_t i = 0; i < ref.size; ++i) {
    const int64_t kIndex = IndexFromLeft(ref, i);
    if (ClassArrayHoldsSubarrays(ref)) {
      LeafSlotsFromLeft(SubarrayAt(ref, kIndex), out);
    } else {
      out.push_back({.ref = ref, .index = kIndex, .name = {}});
    }
  }
}

void CollectClassArrayLeaves(const ClassArrayRef& ref, SimContext& ctx,
                             Arena& arena, std::vector<Logic4Vec>& out) {
  std::vector<ClassArrayLeaf> leaves;
  LeafSlotsFromLeft(ref, leaves);
  for (const ClassArrayLeaf& leaf : leaves)
    out.push_back(ReadClassArrayElement(leaf.ref, leaf.index, ctx, arena));
}

bool ReadClassArrayValues(const Expr* src, SimContext& ctx, Arena& arena,
                          ClassArrayValues& out) {
  ClassArrayRef ref;
  if (!ResolveClassArray(src, ctx, arena, ref)) return false;
  CollectClassArrayLeaves(ref, ctx, arena, out.leaves);
  out.shape.push_back(ref.size);
  const std::vector<uint32_t>& sizes = ref.prop->dim_sizes;
  for (size_t d = ref.dim + 1; d < sizes.size(); ++d)
    out.shape.push_back(sizes[d]);
  return true;
}

bool ClassArrayLeafValues(const Expr* src, SimContext& ctx, Arena& arena,
                          std::vector<Logic4Vec>& out) {
  ClassArrayValues values;
  if (!ReadClassArrayValues(src, ctx, arena, values)) return false;
  out.insert(out.end(), values.leaves.begin(), values.leaves.end());
  return true;
}

bool PropertyArrayElements(const Expr* src, SimContext& ctx, Arena& arena,
                           std::vector<Logic4Vec>& out) {
  if (src->kind == ExprKind::kSelect)
    return ClassArrayLeafValues(src, ctx, arena, out);
  if (src->kind != ExprKind::kIdentifier &&
      src->kind != ExprKind::kMemberAccess) {
    return false;
  }
  if (ClassArrayLeafValues(src, ctx, arena, out)) return true;
  const QueueObject* q = FindQueueOfBase(src, ctx, arena);
  if (q == nullptr) return false;
  AppendElementsAsRead(*q, out);
  return true;
}

static bool IsNameOfNoQueueProperty(const Expr* lhs, SimContext& ctx,
                                    Arena& arena) {
  return lhs->kind == ExprKind::kIdentifier &&
         (ctx.FindQueue(lhs->text) != nullptr ||
          FindQueueOfBase(lhs, ctx, arena) == nullptr);
}

static bool AssignQueueProperty(const Expr* lhs,
                                const std::vector<Logic4Vec>& elems,
                                SimContext& ctx, Arena& arena) {
  ClassObject* owner = nullptr;
  QueueObject* q = FindQueueOfBase(lhs, ctx, arena, &owner);
  if (q == nullptr) return false;
  q->elements.clear();
  for (const auto& elem : elems)
    q->elements.push_back(
        SizedForQueueElement(*q, OwnRhsWords(elem, arena), arena));
  q->AssignFreshIds();
  ++q->generation;
  AnnounceQueueChange(lhs, owner, ctx);
  return true;
}

void StoreClassArrayPattern(const ClassArrayRef& dst_ref, const Expr* rhs,
                            SimContext& ctx, Arena& arena) {
  if (ClassArrayHoldsSubarrays(dst_ref)) {
    StoreNestedClassArrayPattern(dst_ref, rhs, ctx, arena);
    return;
  }
  ClassArrayRef dst = dst_ref;
  if (dst.prop->is_dynamic)
    dst.size =
        static_cast<uint32_t>(SpreadPatternItems(rhs, ctx, arena).size());
  ArrayInfo shape;
  shape.lo = static_cast<uint32_t>(dst.lo);
  shape.size = dst.size;
  shape.is_descending = dst.prop->array_descending;
  shape.elem_width = dst.prop->width;
  shape.is_4state = dst.prop->is_4state;
  const ArrayPatternTarget kTarget{shape, nullptr};
  std::vector<Logic4Vec> values;
  values.reserve(dst.size);
  for (uint32_t i = 0; i < dst.size; ++i)
    values.push_back(PatternItemAt(rhs, kTarget, i, ctx, arena));
  if (dst.prop->is_dynamic) ResizeClassArray(dst, dst.size, ctx, arena);
  for (uint32_t i = 0; i < dst.size; ++i)
    StoreClassArrayElement(dst, IndexFromLeft(dst, i), values[i], ctx, arena);
}

static bool NonPropertyArrayElements(const Expr* src, SimContext& ctx,
                                     Arena& arena,
                                     std::vector<Logic4Vec>& out) {
  if (src->kind == ExprKind::kConcatenation) {
    out = CollectConcatElements(src, ctx, arena);
    return true;
  }
  return CollectArrayItemElements(src, ctx, arena, out);
}

static void ReportClassArraySizeMismatch(const Expr* rhs, SourceLoc assign_loc,
                                         size_t expected, size_t got,
                                         SimContext& ctx) {
  if (rhs->kind == ExprKind::kConcatenation) {
    ctx.GetDiag().Error(
        rhs->range.start,
        "unpacked array concatenation size mismatch: expected " +
            std::to_string(expected) + " elements, got " + std::to_string(got),
        Subclause("10.10"));
    return;
  }
  ctx.GetDiag().Error(assign_loc,
                      "array size mismatch in assignment to fixed-size array",
                      Subclause("7.6"));
}

size_t ClassArrayLeafCount(const ClassArrayRef& ref) {
  size_t count = ref.size;
  const std::vector<uint32_t>& sizes = ref.prop->dim_sizes;
  for (size_t d = ref.dim + 1; d < sizes.size(); ++d) count *= sizes[d];
  return count;
}

void StoreClassArrayLeafValues(ClassArrayRef dst,
                               const std::vector<Logic4Vec>& elems,
                               SimContext& ctx, Arena& arena) {
  if (dst.prop->is_dynamic) {
    dst.size = static_cast<uint32_t>(elems.size());
    ResizeClassArray(dst, dst.size, ctx, arena);
  }
  std::vector<ClassArrayLeaf> leaves;
  LeafSlotsFromLeft(dst, leaves);
  for (size_t k = 0; k < leaves.size(); ++k)
    StoreClassArrayElement(leaves[k].ref, leaves[k].index, elems[k], ctx,
                           arena);
}

struct ClassArrayAssignSite {
  const Expr* rhs;
  SourceLoc assign_loc;
};

static void StoreClassArrayLeaves(const ClassArrayAssignSite& site,
                                  const ClassArrayRef& dst,
                                  const std::vector<Logic4Vec>& elems,
                                  SimContext& ctx, Arena& arena) {
  const size_t kCount =
      dst.prop->is_dynamic ? elems.size() : ClassArrayLeafCount(dst);
  if (kCount != elems.size()) {
    ReportClassArraySizeMismatch(site.rhs, site.assign_loc, kCount,
                                 elems.size(), ctx);
    return;
  }
  StoreClassArrayLeafValues(dst, elems, ctx, arena);
}

static bool ArrayInitElements(const Expr* init, SimContext& ctx, Arena& arena,
                              std::vector<Logic4Vec>& out) {
  if (PropertyArrayElements(init, ctx, arena, out) ||
      NonPropertyArrayElements(init, ctx, arena, out))
    return true;
  const QueueObject* result = FindQueueOfBase(init, ctx, arena);
  if (result == nullptr) return false;
  out = result->elements;
  return true;
}

bool InitClassArray(const ClassArrayRef& ref, const Expr* init, SimContext& ctx,
                    Arena& arena) {
  if (init->kind == ExprKind::kAssignmentPattern) {
    StoreClassArrayPattern(ref, init, ctx, arena);
    return true;
  }
  if (init->kind == ExprKind::kStreamingConcat || IsArrayBitStreamCast(init)) {
    StreamIntoClassArray(ref, BitStreamSource(init, ctx, arena),
                         BitStreamFitOf(init, init->range.start), ctx, arena);
    return true;
  }
  if (IsArrayNew(init)) {
    ClassArrayRef sized = ref;
    if (EvalArrayNewSize(init, ctx, arena, sized.size))
      FillByArrayNew(sized, init, ctx, arena);
    return true;
  }
  if (ref.prop->is_dynamic) {
    StoreClassArrayLeafValues(
        ref, ElementsForUnsized(*ref.prop, init, ctx, arena), ctx, arena);
    return true;
  }
  std::vector<Logic4Vec> elems;
  if (!ArrayInitElements(init, ctx, arena, elems)) return false;
  StoreClassArrayLeaves({.rhs = init, .assign_loc = init->range.start}, ref,
                        elems, ctx, arena);
  return true;
}

bool TryClassArrayWholeAssign(const Stmt* stmt, SimContext& ctx, Arena& arena) {
  const Expr* lhs = stmt->lhs;
  if (lhs == nullptr || (lhs->kind != ExprKind::kIdentifier &&
                         lhs->kind != ExprKind::kMemberAccess &&
                         lhs->kind != ExprKind::kSelect)) {
    return false;
  }
  ClassArrayRef dst;
  const bool kToProperty = ResolveClassArray(lhs, ctx, arena, dst);
  if (!kToProperty && (lhs->kind == ExprKind::kSelect ||
                       IsNameOfNoQueueProperty(lhs, ctx, arena))) {
    return false;
  }
  if (stmt->rhs->kind == ExprKind::kAssignmentPattern) {
    if (kToProperty) StoreClassArrayPattern(dst, stmt->rhs, ctx, arena);
    return kToProperty;
  }
  std::vector<Logic4Vec> elems;
  if (!PropertyArrayElements(stmt->rhs, ctx, arena, elems) &&
      !(kToProperty && NonPropertyArrayElements(stmt->rhs, ctx, arena, elems)))
    return false;
  if (!kToProperty) return AssignQueueProperty(lhs, elems, ctx, arena);
  StoreClassArrayLeaves({.rhs = stmt->rhs, .assign_loc = stmt->range.start},
                        dst, elems, ctx, arena);
  return true;
}

}  // namespace delta
