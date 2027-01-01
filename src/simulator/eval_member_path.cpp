#include "simulator/eval_member_path.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/dyn_struct_member.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_struct_property.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/struct_string_member.h"
#include "simulator/variable.h"

namespace delta {

size_t MemberPathSplit(const std::string& path, SimContext& ctx) {
  size_t first = path.find('.');
  if (first == std::string::npos) return first;
  std::string_view whole = path;
  if (ctx.FindVariable(whole.substr(0, first)) != nullptr) return first;
  for (size_t dot = path.find('.', first + 1); dot != std::string::npos;
       dot = path.find('.', dot + 1)) {
    if (ctx.FindVariable(whole.substr(0, dot)) != nullptr) return dot;
  }
  return first;
}

static Variable* VariableNamed(std::string_view name, SimContext& ctx) {
  return ClassMemberHides(name, ctx) ? nullptr : ctx.FindVariable(name);
}

static const StructTypeInfo* StructLayoutOfWholeName(std::string_view name,
                                                     SimContext& ctx) {
  if (const StructTypeInfo* own = ctx.FindLocalLayout(name)) return own;
  if (ctx.FindLocalVariable(name) != nullptr)
    return ctx.GetVariableStructType(name);
  for (const std::string& key : ctx.ScopedObjectKeys(name)) {
    if (const StructTypeInfo* info = ctx.GetVariableStructType(key))
      return info;
  }
  return nullptr;
}

const StructTypeInfo* StructLayoutOfName(std::string_view name,
                                         SimContext& ctx) {
  if (const StructTypeInfo* info = StructLayoutOfWholeName(name, ctx))
    return info;
  if (name.empty() || name.back() != ']') return nullptr;
  auto open = name.find('[');
  if (open == std::string_view::npos || open == 0) return nullptr;
  return StructLayoutOfWholeName(name.substr(0, open), ctx);
}

static std::string StorageKeyOfLayout(const std::string& key, SimContext& ctx) {
  const StructTypeInfo* info = ctx.GetVariableStructType(key);
  if (info == nullptr || info->type_name == key) return key;
  Variable* own = ctx.FindVariable(key);
  if (own == nullptr || ctx.FindVariable(info->type_name) != own) return key;
  return std::string(info->type_name);
}

static size_t ElementIndicesAt(std::string_view name) {
  if (!name.ends_with(']')) return std::string_view::npos;
  return name.find('[', name.rfind('.') + 1);
}

std::string TagKeyOfName(std::string_view name, SimContext& ctx) {
  const size_t kIndices = ElementIndicesAt(name);
  if (kIndices != std::string_view::npos) {
    return TagKeyOfName(name.substr(0, kIndices), ctx) +
           std::string(name.substr(kIndices));
  }
  if (const Variable* local = ctx.FindLocalVariable(name))
    return std::format("%{}", static_cast<const void*>(local));
  const std::string kEnclosing = ctx.EnclosingScopeKey(name);
  if (!kEnclosing.empty()) return StorageKeyOfLayout(kEnclosing, ctx);
  std::string prefixed = ctx.ActiveInstancePrefix() + std::string(name);
  if (ctx.GetVariableStructType(prefixed) != nullptr)
    return StorageKeyOfLayout(prefixed, ctx);
  return std::string(name);
}

const StructTypeInfo* PropertyAggregateLayout(std::string_view name,
                                              SimContext& ctx,
                                              std::string& key) {
  ClassObject* obj = nullptr;
  std::string_view prop = name;
  size_t dot = name.find('.');
  if (dot == std::string_view::npos) {
    if (NameDenotesVariable(name, ctx)) return nullptr;
    obj = ctx.CurrentThis();
  } else {
    std::string_view base = name.substr(0, dot);
    prop = name.substr(dot + 1);
    if (prop.find('.') != std::string_view::npos) return nullptr;
    const Variable* handle = VariableNamed(base, ctx);
    if (handle == nullptr || StructLayoutOfName(base, ctx) != nullptr)
      return nullptr;
    obj = ctx.GetClassObject(handle->value.ToUint64());
  }
  if (obj == nullptr) return nullptr;
  const ClassTypeInfo::PropertyInfo* info = obj->type->FindProperty(prop);
  if (info == nullptr || info->type_name.empty() || info->is_unpacked_array)
    return nullptr;
  const StructTypeInfo* layout = ctx.FindStructType(info->type_name);
  if (layout == nullptr) return nullptr;
  key = "@" + std::to_string(obj->handle) + "." + std::string(prop);
  return layout;
}

const StructTypeInfo* TaggedMemberLayout(const StructTypeInfo& sinfo,
                                         std::string_view member) {
  for (const auto& field : sinfo.fields) {
    if (field.name == member && field.nested) return field.nested;
  }
  return nullptr;
}

static const ClassTypeInfo* StaticPropertyClassOf(const Expr* base,
                                                  SimContext& ctx, Arena& arena,
                                                  std::string_view& name) {
  if (base->kind == ExprKind::kIdentifier) {
    if (NameDenotesVariable(base->text, ctx)) return nullptr;
    name = base->text;
    const ClassTypeInfo* method_cls = ctx.CurrentMethodClass();
    return method_cls != nullptr ? method_cls->StaticPropertyOwner(name)
                                 : nullptr;
  }
  if (base->kind != ExprKind::kMemberAccess || !base->is_scope_resolution) {
    return nullptr;
  }
  name = base->rhs->text;
  const ClassTypeInfo* cls = ScopeNamedSpecialization(base->lhs, ctx, arena);
  if (cls == nullptr) cls = ctx.FindClassType(ScopedClassKey(base->lhs, arena));
  return cls != nullptr ? cls->StaticPropertyDeclarer(name) : nullptr;
}

bool ResolveStaticPropertyBase(const Expr* base, SimContext& ctx, Arena& arena,
                               StaticPropertyRef& out) {
  if (base == nullptr) return false;
  std::string_view name;
  const ClassTypeInfo* cls = StaticPropertyClassOf(base, ctx, arena, name);
  if (cls == nullptr) return false;
  auto it = cls->static_properties.find(std::string(name));
  if (it == cls->static_properties.end()) return false;
  out = {cls, &it->second, name};
  return true;
}

ClassObject* StaticPropertyObject(const StaticPropertyRef& ref, SimContext& ctx,
                                  std::string_view* declared_key) {
  const ClassTypeInfo::PropertyInfo* prop = ref.owner->FindProperty(ref.name);
  if (prop != nullptr && prop->IsArray()) return nullptr;
  *declared_key = PropertyClassName(nullptr, ref.owner, ref.name, ctx);
  const ClassTypeInfo* declared = ctx.FindClassType(*declared_key);
  if (declared == nullptr || declared->decl == nullptr) return nullptr;
  return ctx.GetClassObject(ref.slot->ToUint64());
}

bool ResolveStaticHandlePath(const Expr* access, SimContext& ctx, Arena& arena,
                             StaticPropertyRef& ref, std::string& path) {
  path.clear();
  const Expr* base = access;
  while (base->kind == ExprKind::kMemberAccess && !base->is_scope_resolution) {
    std::string member(base->rhs->text);
    if (!path.empty()) {
      member += '.';
      member += path;
    }
    path = std::move(member);
    base = base->lhs;
  }
  return base != access && ResolveStaticPropertyBase(base, ctx, arena, ref);
}

const ClassTypeInfo* HeldObjectClass(const ClassObject* holder,
                                     const ClassTypeInfo* from,
                                     std::string_view name,
                                     const ClassObject* held, SimContext& ctx) {
  const ClassTypeInfo* declared = ctx.FindClassType(
      PropertyClassName(holder, from, name.substr(0, name.find('[')), ctx));
  return declared != nullptr ? declared : held->type;
}

Logic4Vec ReadThroughHandle(const ClassObject& obj, const Expr* access,
                            SimContext& ctx, Arena& arena) {
  const ClassTypeInfo* declared = DeclaredClassOfHandle(access->lhs, ctx);
  if (declared == nullptr) declared = obj.type;
  Logic4Vec held = obj.GetPropertyForType(access->rhs->text, declared, arena);
  MarkStringProperty(held, declared, access->rhs->text, ctx);
  return held;
}

static const ClassTypeInfo* ClassSeenThrough(const Expr* access,
                                             SimContext& ctx) {
  if (access->is_scope_resolution) return nullptr;
  return DeclaredClassOfHandle(access->lhs, ctx);
}

static bool ReadsThroughNull(const Expr* access, SimContext& ctx,
                             Arena& arena) {
  return EvalExpr(access->lhs, ctx, arena).ToUint64() == kNullClassHandle;
}

const ClassTypeInfo* NullHandleStaticDeclarer(const Expr* access,
                                              SimContext& ctx, Arena& arena) {
  const ClassTypeInfo* cls = ClassSeenThrough(access, ctx);
  const ClassTypeInfo* declarer =
      cls != nullptr ? cls->StaticPropertyDeclarer(access->rhs->text) : nullptr;
  return declarer != nullptr && ReadsThroughNull(access, ctx, arena) ? declarer
                                                                     : nullptr;
}

bool TryReadDeclaredStatic(const Expr* access, SimContext& ctx,
                           Logic4Vec& out) {
  const ClassTypeInfo* cls = ClassSeenThrough(access, ctx);
  return cls != nullptr &&
         TryInheritedStaticMember(cls, access->rhs->text, ctx, out);
}

bool TryNullHandleStaticMember(const Expr* expr, SimContext& ctx, Arena& arena,
                               Logic4Vec& out) {
  Logic4Vec held;
  if (!TryReadDeclaredStatic(expr, ctx, held) ||
      !ReadsThroughNull(expr, ctx, arena)) {
    return false;
  }
  out = held;
  return true;
}

bool TryStaticHandleMember(const Expr* expr, SimContext& ctx, Arena& arena,
                           Logic4Vec& out) {
  StaticPropertyRef ref;
  std::string path;
  if (!ResolveStaticHandlePath(expr, ctx, arena, ref, path)) return false;
  std::string_view declared_key;
  ClassObject* obj = StaticPropertyObject(ref, ctx, &declared_key);
  if (obj == nullptr) return false;
  out = ResolveClassFieldChain(obj, ctx.FindClassType(declared_key), path, ctx,
                               arena);
  return true;
}

const StructTypeInfo* StaticPropertyStructLayout(const StaticPropertyRef& ref,
                                                 SimContext& ctx) {
  const ClassTypeInfo::PropertyInfo* prop = ref.owner->FindProperty(ref.name);
  if (prop != nullptr && !prop->type_name.empty())
    return ctx.FindStructType(prop->type_name);
  const DataType* declared = ClassNameType(ref.owner, ref.name);
  return declared != nullptr ? DeclaredTypeLayout(*declared, ctx) : nullptr;
}

bool TryStaticStructMember(const Expr* expr, SimContext& ctx, Arena& arena,
                           Logic4Vec& out) {
  StaticPropertyRef ref;
  std::string path;
  if (!ResolveStaticHandlePath(expr, ctx, arena, ref, path)) return false;
  const StructTypeInfo* layout = StaticPropertyStructLayout(ref, ctx);
  if (layout == nullptr) return false;
  out = ExtractStructField(*ref.slot, layout, path, arena);
  return true;
}

const Expr* MemberChainRoot(const Expr* access, std::string& path) {
  path.clear();
  const Expr* e = access;
  while (e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution) {
    if (!path.empty()) path.insert(0, 1, '.');
    path.insert(0, e->rhs->text);
    e = e->lhs;
  }
  return e;
}

static bool MemberChainPath(const Expr* access, std::string_view& root,
                            std::string& path) {
  const Expr* e = MemberChainRoot(access, path);
  if (e == access || e->kind != ExprKind::kIdentifier) return false;
  root = e->text;
  return true;
}

static bool MemberChainKey(const Expr* access, std::string& key,
                           std::string& path) {
  const Expr* e = MemberChainRoot(access, path);
  if (e == access) return false;
  if (e->kind == ExprKind::kIdentifier) {
    key = e->text;
    return true;
  }
  if (!e->is_scope_resolution) return false;
  key = std::string(e->lhs->text) + "." + std::string(e->rhs->text);
  return true;
}

static const StructTypeInfo* PropertyStructLayout(const ClassObject* obj,
                                                  std::string_view name,
                                                  SimContext& ctx) {
  for (const ClassTypeInfo* t = obj->type; t != nullptr; t = t->parent) {
    for (const auto& p : t->properties) {
      if (p.name != name || p.is_static) continue;
      return p.type_name.empty() ? nullptr : ctx.FindStructType(p.type_name);
    }
  }
  return nullptr;
}

struct StructRoot {
  Logic4Vec* value = nullptr;
  Variable* var = nullptr;
  const StructTypeInfo* info = nullptr;
};

static bool PropertyRoot(ClassObject* obj, std::string_view prop,
                         SimContext& ctx, StructRoot& root) {
  if (obj == nullptr) return false;
  auto it = obj->properties.find(std::string(prop));
  if (it == obj->properties.end()) return false;
  root.info = PropertyStructLayout(obj, prop, ctx);
  if (root.info == nullptr) return false;
  if (it->second.width < root.info->total_width) {
    Logic4Vec wide = MakeLogic4Vec(ctx.GetArena(), root.info->total_width);
    DepositBitField(wide, 0, it->second, it->second.width);
    it->second = wide;
  }
  root.value = &it->second;
  return true;
}

static bool StaticPropertyRoot(const ClassObject* obj, std::string_view prop,
                               SimContext& ctx, StructRoot& root) {
  const ClassTypeInfo* owner = obj->type->StaticPropertyDeclarer(prop);
  if (owner == nullptr) return false;
  Logic4Vec& slot = owner->static_properties.at(std::string(prop));
  const StructTypeInfo* info =
      StaticPropertyStructLayout({owner, &slot, prop}, ctx);
  if (info == nullptr) return false;
  root = {&slot, nullptr, info};
  return true;
}

static bool FindStructRoot(std::string_view name, std::string& path,
                           SimContext& ctx, StructRoot& root) {
  Variable* var = VariableNamed(name, ctx);
  if (var != nullptr) {
    if (const StructTypeInfo* info = StructLayoutOfName(name, ctx)) {
      root = {&var->value, var, info};
      return true;
    }
  }
  ClassObject* obj = nullptr;
  if (name == "this") {
    obj = ctx.CurrentThis();
  } else if (var != nullptr && !ctx.GetVariableClassType(name).empty()) {
    obj = ctx.GetClassObject(var->value.ToUint64());
  }
  if (obj != nullptr) {
    auto dot = path.find('.');
    if (dot == std::string::npos) return false;
    std::string prop = path.substr(0, dot);
    path.erase(0, dot + 1);
    return PropertyRoot(obj, prop, ctx, root) ||
           StaticPropertyRoot(obj, prop, ctx, root);
  }
  return var == nullptr && PropertyRoot(ctx.CurrentThis(), name, ctx, root);
}

static const StructTypeInfo* StaticPropertyLayout(const Expr* base,
                                                  SimContext& ctx) {
  StaticPropertyRef ref;
  if (!ResolveStaticPropertyBase(base, ctx, ctx.GetArena(), ref))
    return nullptr;
  return StaticPropertyStructLayout(ref, ctx);
}

const StructTypeInfo* FieldStructLayout(const StructFieldInfo& member,
                                        SimContext& ctx) {
  return member.nested != nullptr ? member.nested
                                  : ctx.FindStructType(member.type_name);
}

static const StructTypeInfo* MemberElementLayout(const Expr* access,
                                                 SimContext& ctx) {
  const StructFieldInfo* member = ResolveStructMember(access, ctx);
  if (member == nullptr) return nullptr;
  const bool kHasElements = member->is_assoc || !member->elem_dims.empty() ||
                            member->packed_elem_width != 0;
  return kHasElements ? FieldStructLayout(*member, ctx) : nullptr;
}

const StructTypeInfo* MemberStructLayout(const Expr* access, SimContext& ctx) {
  const StructFieldInfo* member = ResolveStructMember(access, ctx);
  return member != nullptr ? FieldStructLayout(*member, ctx) : nullptr;
}

static const StructTypeInfo* IdentifierElementLayout(const Expr* base,
                                                     SimContext& ctx) {
  const ClassObject* self = ctx.CurrentThis();
  if (self != nullptr && ctx.FindLocalVariable(base->text) == nullptr) {
    if (const StructTypeInfo* info =
            PropertyStructLayout(self, base->text, ctx))
      return info;
  }
  if (const StructTypeInfo* info = StructLayoutOfName(base->text, ctx))
    return info;
  return StaticPropertyLayout(base, ctx);
}

static const StructTypeInfo* ScopedElementLayout(const Expr* base,
                                                 SimContext& ctx) {
  if (const StructTypeInfo* info =
          StructLayoutOfName(HierarchicalReferenceName(base), ctx))
    return info;
  return StaticPropertyLayout(base, ctx);
}

const StructTypeInfo* ContainerElementLayout(const Expr* base,
                                             SimContext& ctx) {
  if (base->kind == ExprKind::kSelect)
    return ContainerElementLayout(base->base, ctx);
  if (base->kind == ExprKind::kIdentifier)
    return IdentifierElementLayout(base, ctx);
  if (const StructTypeInfo* info = MemberElementLayout(base, ctx)) return info;
  if (base->is_scope_resolution) return ScopedElementLayout(base, ctx);
  if (base->kind != ExprKind::kMemberAccess) return nullptr;
  std::string_view name;
  std::string path;
  if (!MemberChainPath(base, name, path)) {
    const StructTypeInfo* held = LayoutBehindAHandle(base, ctx);
    return held != nullptr ? held : LayoutBehindAnInstance(base, ctx);
  }
  ClassObject* obj = nullptr;
  const bool kOneLevel = path.find('.') == std::string::npos;
  if (kOneLevel && name == "this") {
    obj = ctx.CurrentThis();
  } else if (const Variable* var = VariableNamed(name, ctx);
             kOneLevel && var != nullptr &&
             !ctx.GetVariableClassType(name).empty()) {
    obj = ctx.GetClassObject(var->value.ToUint64());
  }
  return obj != nullptr
             ? PropertyStructLayout(obj, path, ctx)
             : StructLayoutOfName(HierarchicalReferenceName(base), ctx);
}

bool PropertyPackedMemberBits(const Expr* access, const ClassObject* obj,
                              SimContext& ctx, PackedMemberBits& out) {
  std::string path;
  if (access == nullptr || obj == nullptr ||
      access->kind != ExprKind::kMemberAccess ||
      !MemberChainPath(access, out.prop, path)) {
    return false;
  }
  const StructTypeInfo* info = PropertyStructLayout(obj, out.prop, ctx);
  if (info == nullptr || !info->is_packed) return false;
  out.offset = 0;
  const StructFieldInfo* field = ResolveStructField(info, path, &out.offset);
  if (field == nullptr) return false;
  out.width = field->width;
  return true;
}

const StructTypeInfo* StructLayoutOfOperand(const Expr* e, SimContext& ctx) {
  if (e == nullptr) return nullptr;
  if (e->kind == ExprKind::kIdentifier) return StructLayoutOfName(e->text, ctx);
  std::string_view name;
  std::string path;
  if (e->kind != ExprKind::kMemberAccess || !MemberChainPath(e, name, path))
    return nullptr;
  if (path.find('.') == std::string::npos) {
    const Variable* var = VariableNamed(name, ctx);
    ClassObject* obj = name == "this" ? ctx.CurrentThis() : nullptr;
    if (var != nullptr && !ctx.GetVariableClassType(name).empty())
      obj = ctx.GetClassObject(var->value.ToUint64());
    if (obj != nullptr) return PropertyStructLayout(obj, path, ctx);
  }
  StructRoot root;
  if (!FindStructRoot(name, path, ctx, root)) return nullptr;
  if (path.empty()) return root.info;
  uint32_t offset = 0;
  const StructFieldInfo* field = ResolveStructField(root.info, path, &offset);
  return field != nullptr ? field->nested : nullptr;
}

static bool NamedStructRoot(const Expr* access, SimContext& ctx,
                            StructRoot& root, std::string& path) {
  std::string key;
  const bool kIndexed = !MemberChainKey(access, key, path);
  if ((kIndexed && !HeadNamesAnInstance(access, ctx)) ||
      StartsAtAClassMember(access, ctx))
    return false;
  const std::string kName =
      kIndexed ? EvaluatedHierarchicalPath(access, ctx, ctx.GetArena())
               : HierarchicalReferenceName(access);
  const size_t kDot = MemberPathSplit(kName, ctx);
  if (kDot == std::string::npos) return false;
  const std::string_view kBase = std::string_view(kName).substr(0, kDot);
  Variable* var = ctx.FindVariable(kBase);
  const StructTypeInfo* info =
      var != nullptr ? StructLayoutOfName(kBase, ctx) : nullptr;
  if (info == nullptr) return false;
  root = {&var->value, var, info};
  path = kName.substr(kDot + 1);
  return true;
}

static Logic4Vec* QueueElementSlot(const Expr* element, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  QueueObject* queue = FindQueueOfBase(element->base, ctx, arena, nullptr);
  if (queue == nullptr) return nullptr;
  const auto kPos = HeldQueuePosition(element->index, *queue, ctx, arena);
  return kPos ? &queue->elements[*kPos] : nullptr;
}

static bool ElementStructRoot(const Expr* access, SimContext& ctx,
                              StructRoot& root, std::string& path) {
  const Expr* element = MemberChainRoot(access, path);
  if (element->kind != ExprKind::kSelect) return false;
  Variable* var = TryResolveArrayElement(element, ctx);
  std::string name;
  if (var == nullptr && !SelectsOwnProperty(element, ctx) &&
      BuildCompoundLhsName(element, ctx, ctx.GetArena(), name))
    var = ctx.FindVariable(name);
  Logic4Vec* slot =
      var != nullptr ? &var->value : QueueElementSlot(element, ctx);
  const StructTypeInfo* info =
      slot != nullptr ? ContainerElementLayout(element, ctx) : nullptr;
  if (info == nullptr) return false;
  root = {slot, var, info};
  return true;
}

static bool StaticStructRoot(const Expr* access, SimContext& ctx,
                             StructRoot& root, std::string& path) {
  StaticPropertyRef ref;
  if (!ResolveStaticHandlePath(access, ctx, ctx.GetArena(), ref, path))
    return false;
  const StructTypeInfo* info = StaticPropertyStructLayout(ref, ctx);
  if (info == nullptr) return false;
  root = {ref.slot, nullptr, info};
  return true;
}

static bool HeldStructRoot(const Expr* access, SimContext& ctx,
                           StructRoot& root, std::string& path) {
  if (NamedStructRoot(access, ctx, root, path) ||
      ElementStructRoot(access, ctx, root, path))
    return true;
  std::string_view name;
  if (MemberChainPath(access, name, path) &&
      FindStructRoot(name, path, ctx, root))
    return true;
  return StaticStructRoot(access, ctx, root, path);
}

static const StructFieldInfo* HeldMemberOf(const Expr* access, SimContext& ctx,
                                           StructRoot& root, uint32_t& offset) {
  if (access->kind != ExprKind::kMemberAccess) return nullptr;
  std::string path;
  if (!HeldStructRoot(access, ctx, root, path)) return nullptr;
  return ResolveStructField(root.info, path, &offset);
}

QueueObject* ResolveStructDynMember(const Expr* access, SimContext& ctx,
                                    Arena& arena, bool write) {
  StructRoot root;
  uint32_t offset = 0;
  const StructFieldInfo* field = HeldMemberOf(access, ctx, root, offset);
  if (field == nullptr || !field->is_dynamic) return nullptr;
  if (!write) {
    QueueObject* held = DynMemberQueue(
        ExtractBitField(arena, *root.value, offset, field->width), ctx);
    return held != nullptr ? held : DynMemberEmpty(*field, ctx);
  }
  QueueObject* copy = DynMemberForWrite(*root.value, offset, *field, ctx);
  if (root.var != nullptr) root.var->NotifyWatchers();
  return copy;
}

AssocArrayObject* ResolveStructAssocMember(const Expr* access, SimContext& ctx,
                                           Arena& arena, bool write) {
  StructRoot root;
  uint32_t offset = 0;
  const StructFieldInfo* field = HeldMemberOf(access, ctx, root, offset);
  if (field == nullptr || !field->is_assoc) return nullptr;
  if (write) {
    AssocArrayObject* copy =
        AssocMemberForWrite(*root.value, offset, *field, ctx);
    if (root.var != nullptr) root.var->NotifyWatchers();
    return copy;
  }
  AssocArrayObject* held = AssocMemberObject(
      ExtractBitField(arena, *root.value, offset, field->width), ctx);
  return held != nullptr ? held : AssocMemberEmpty(*field, ctx);
}

static const StructFieldInfo* StaticStructMember(const Expr* access,
                                                 SimContext& ctx) {
  StaticPropertyRef ref;
  std::string path;
  if (!ResolveStaticHandlePath(access, ctx, ctx.GetArena(), ref, path))
    return nullptr;
  const StructTypeInfo* layout = StaticPropertyStructLayout(ref, ctx);
  if (layout == nullptr) return nullptr;
  uint32_t offset = 0;
  return ResolveStructField(layout, path, &offset);
}

namespace {

struct ContainerMember {
  const Expr* select = nullptr;
  const StructTypeInfo* info = nullptr;
  const StructFieldInfo* field = nullptr;
  uint32_t offset = 0;
};

}  // namespace

static const Expr* SelectUnderMembers(const Expr* expr, std::string& path) {
  path = std::string(expr->rhs->text);
  const Expr* at = expr->lhs;
  for (; at->kind == ExprKind::kMemberAccess; at = at->lhs)
    path.insert(0, std::string(at->rhs->text) + ".");
  return at;
}

static bool FindContainerMember(const Expr* expr, SimContext& ctx,
                                ContainerMember& out) {
  std::string path;
  out.select = SelectUnderMembers(expr, path);
  if (out.select->kind != ExprKind::kSelect) return false;
  out.info = ContainerElementLayout(out.select->base, ctx);
  if (out.info == nullptr) return false;
  out.field = ResolveStructField(out.info, path, &out.offset);
  return out.field != nullptr;
}

const StructFieldInfo* ResolveStructMember(const Expr* access,
                                           SimContext& ctx) {
  if (access->kind != ExprKind::kMemberAccess) return nullptr;
  std::string key;
  std::string path;
  if (!MemberChainKey(access, key, path)) {
    ContainerMember member;
    return FindContainerMember(access, ctx, member)
               ? member.field
               : PropertyMemberBehindAHandle(access, ctx);
  }
  StructRoot root;
  if (!FindStructRoot(key, path, ctx, root))
    return StaticStructMember(access, ctx);
  uint32_t offset = 0;
  return ResolveStructField(root.info, path, &offset);
}

bool HoldsMemberOfKind(const StructFieldInfo* field, DataTypeKind kind) {
  return field != nullptr && field->type_kind == kind;
}

static Variable* RootMemberEvent(const StructRoot& root, uint32_t offset,
                                 SimContext& ctx) {
  Logic4Vec bits = ExtractBitField(ctx.GetArena(), *root.value, offset,
                                   kEventMemberHandleWidth);
  return HoldsNullEvent(bits) ? nullptr : ctx.EventOfIdentity(bits.ToUint64());
}

static Variable* ElementMemberEvent(const Expr* access,
                                    const ContainerMember& member,
                                    SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  Logic4Vec bits = ExtractBitField(arena, EvalExpr(member.select, ctx, arena),
                                   member.offset, kEventMemberHandleWidth);
  if (HoldsNullEvent(bits)) return nullptr;
  if (Variable* held = ctx.EventOfIdentity(bits.ToUint64())) return held;
  const uint64_t kIdentity = NewMemberEvent(ctx);
  PerformBlockingAssign(
      access, MakeLogic4VecVal(arena, kEventMemberHandleWidth, kIdentity), ctx,
      arena);
  return ctx.EventOfIdentity(kIdentity);
}

const StructFieldInfo* StructMemberField(const Expr* access, SimContext& ctx) {
  StructRoot root;
  uint32_t offset = 0;
  if (const StructFieldInfo* field = HeldMemberOf(access, ctx, root, offset))
    return field;
  return ResolveStructMember(access, ctx);
}

Variable* StructMemberEvent(const Expr* access, SimContext& ctx) {
  if (access->kind != ExprKind::kMemberAccess || access->is_scope_resolution)
    return nullptr;
  ContainerMember member;
  const bool kInElement = FindContainerMember(access, ctx, member);
  StructRoot root;
  uint32_t offset = 0;
  const StructFieldInfo* field =
      kInElement ? member.field : HeldMemberOf(access, ctx, root, offset);
  if (!HoldsMemberOfKind(field, DataTypeKind::kEvent)) return nullptr;
  return kInElement ? ElementMemberEvent(access, member, ctx)
                    : RootMemberEvent(root, offset, ctx);
}

static const StructFieldInfo* HierarchicalStructMember(const Expr* access,
                                                       SimContext& ctx) {
  StructRoot root;
  std::string path;
  uint32_t offset = 0;
  return NamedStructRoot(access, ctx, root, path)
             ? ResolveStructField(root.info, path, &offset)
             : nullptr;
}

const StructFieldInfo* NamedStructMember(const Expr* access, SimContext& ctx) {
  const StructFieldInfo* field = ResolveStructMember(access, ctx);
  return field != nullptr ? field : HierarchicalStructMember(access, ctx);
}

const StructFieldInfo* ResolveStructArrayMember(const Expr* access,
                                                SimContext& ctx) {
  const StructFieldInfo* field = NamedStructMember(access, ctx);
  return field != nullptr && field->elem_count > 0 ? field : nullptr;
}

uint32_t StringMemberLength(const Expr* access, SimContext& ctx) {
  return static_cast<uint32_t>(
      Logic4VecToString(EvalExpr(access, ctx, ctx.GetArena())).size());
}

static const StructFieldInfo* StaticElementRoot(const Expr* access,
                                                SimContext& ctx,
                                                StructArrayElementRef& out,
                                                uint32_t& offset) {
  StaticPropertyRef ref;
  std::string path;
  if (!ResolveStaticHandlePath(access, ctx, ctx.GetArena(), ref, path))
    return nullptr;
  const StructTypeInfo* layout = StaticPropertyStructLayout(ref, ctx);
  if (layout == nullptr) return nullptr;
  out.value = ref.slot;
  out.owner = ref.owner;
  out.holder_width = layout->total_width;
  return ResolveStructField(layout, path, &offset);
}

static const StructFieldInfo* ElementRoot(const Expr* access, SimContext& ctx,
                                          StructArrayElementRef& out,
                                          uint32_t& offset) {
  StructRoot root;
  if (const StructFieldInfo* field = HeldMemberOf(access, ctx, root, offset)) {
    out.value = root.value;
    out.var = root.var;
    return field;
  }
  ContainerMember member;
  if (!FindContainerMember(access, ctx, member))
    return StaticElementRoot(access, ctx, out, offset);
  out.holder = member.select;
  out.holder_width = member.info->total_width;
  offset = member.offset;
  return member.field;
}

static bool ResolveSelectedHolder(const Expr* base, SimContext& ctx,
                                  Arena& arena, StructArrayElementRef& out,
                                  uint32_t& offset) {
  if (base->kind == ExprKind::kMemberAccess) {
    const StructFieldInfo* field = ElementRoot(base, ctx, out, offset);
    if (field == nullptr || field->elem_count == 0) return false;
    out.field = field;
    out.width = field->width;
    out.in_range = true;
    return true;
  }
  if (!ResolveStructArrayElement(base, ctx, arena, out) ||
      out.depth >= out.field->elem_dims.size())
    return false;
  offset = out.bit_offset;
  return true;
}

bool ResolveStructArrayElement(const Expr* select, SimContext& ctx,
                               Arena& arena, StructArrayElementRef& out) {
  if (select->kind != ExprKind::kSelect || select->index_end != nullptr)
    return false;
  uint32_t offset = 0;
  if (!ResolveSelectedHolder(select->base, ctx, arena, out, offset))
    return false;
  const PackedRange& dim = out.field->elem_dims[out.depth++];
  const auto kCount =
      static_cast<uint32_t>(dim.HighIndex() - dim.LowIndex() + 1);
  out.width /= kCount;
  if (!out.in_range) return true;
  out.in_range = false;
  Logic4Vec idx = EvalExpr(select->index, ctx, arena);
  if (!idx.IsKnown()) return true;
  const int64_t kIndex = SelectBoundValue(idx);
  if (!dim.Contains(kIndex)) return true;
  const auto kPos = static_cast<uint32_t>(
      dim.left <= dim.right ? kIndex - dim.left : dim.left - kIndex);
  out.bit_offset = offset + (kCount - 1 - kPos) * out.width;
  out.in_range = true;
  return true;
}

const StructFieldInfo* MemberArrayOperand(const Expr* e, SimContext& ctx,
                                          size_t& depth) {
  depth = 0;
  const Expr* base = e;
  for (; base->kind == ExprKind::kSelect && base->index_end == nullptr;
       base = base->base)
    ++depth;
  if (base->kind != ExprKind::kMemberAccess) return nullptr;
  const StructFieldInfo* field = ResolveStructArrayMember(base, ctx);
  return field != nullptr && depth < field->elem_dims.size() ? field : nullptr;
}

uint32_t MemberLeafCount(const StructFieldInfo& field, size_t depth) {
  uint32_t count = 1;
  for (size_t d = depth; d < field.elem_dims.size(); ++d) {
    const PackedRange& dim = field.elem_dims[d];
    count *= static_cast<uint32_t>(dim.HighIndex() - dim.LowIndex() + 1);
  }
  return count;
}

ArrayInfo MemberArrayShape(const StructFieldInfo& field, size_t depth) {
  ArrayInfo shape;
  const PackedRange& outer = field.elem_dims[depth];
  shape.lo = static_cast<uint32_t>(outer.LowIndex());
  shape.size = static_cast<uint32_t>(outer.HighIndex() - outer.LowIndex() + 1);
  shape.elem_width = field.width / MemberLeafCount(field, 0);
  shape.is_descending = outer.left > outer.right;
  if (field.elem_dims.size() - depth < 2) return shape;
  for (size_t d = depth; d < field.elem_dims.size(); ++d) {
    const PackedRange& dim = field.elem_dims[d];
    shape.dim_los.push_back(static_cast<uint32_t>(dim.LowIndex()));
    shape.dim_sizes.push_back(
        static_cast<uint32_t>(dim.HighIndex() - dim.LowIndex() + 1));
    shape.dim_descending.push_back(dim.left > dim.right);
  }
  return shape;
}

void SplitMemberArray(const MemberArrayPart& part, const Logic4Vec& bits,
                      Arena& arena, std::vector<Logic4Vec>& out) {
  const StructFieldInfo& field = part.field;
  const uint32_t kLeaves = MemberLeafCount(field, part.depth);
  const uint32_t kWidth = bits.width / kLeaves;
  for (uint32_t k = 0; k < kLeaves; ++k) {
    out.push_back(TypedMemberValue(
        ExtractBitField(arena, bits, (kLeaves - 1 - k) * kWidth, kWidth),
        field.type_kind, field.is_signed, arena));
  }
}

bool CollectMemberArrayLeaves(const Expr* e, SimContext& ctx, Arena& arena,
                              std::vector<Logic4Vec>& out) {
  size_t depth = 0;
  const StructFieldInfo* field = MemberArrayOperand(e, ctx, depth);
  if (field == nullptr) return false;
  SplitMemberArray({.field = *field, .depth = depth}, EvalExpr(e, ctx, arena),
                   arena, out);
  return true;
}

constexpr std::array kTwoStateMemberKinds = {
    DataTypeKind::kBit,    DataTypeKind::kByte,     DataTypeKind::kShortint,
    DataTypeKind::kInt,    DataTypeKind::kLongint,  DataTypeKind::kShortreal,
    DataTypeKind::kReal,   DataTypeKind::kRealtime, DataTypeKind::kString,
    DataTypeKind::kChandle};

static bool LayoutIsTwoState(const StructTypeInfo& layout, SimContext& ctx);

DataTypeKind MemberTypeKind(const StructFieldInfo& f, const SimContext& ctx) {
  return f.type_kind == DataTypeKind::kNamed ? ctx.FindTypeKind(f.type_name)
                                             : f.type_kind;
}

bool MemberIsTwoState(const StructFieldInfo& f, SimContext& ctx) {
  if (f.nested != nullptr) return LayoutIsTwoState(*f.nested, ctx);
  return std::ranges::find(kTwoStateMemberKinds, MemberTypeKind(f, ctx)) !=
         kTwoStateMemberKinds.end();
}

static bool LayoutIsTwoState(const StructTypeInfo& layout, SimContext& ctx) {
  return std::ranges::all_of(layout.fields, [&](const StructFieldInfo& f) {
    return MemberIsTwoState(f, ctx);
  });
}

bool NonexistentMemberIsZero(const StructFieldInfo& f, SimContext& ctx) {
  if (MemberIsTwoState(f, ctx)) return true;
  const DataTypeKind kKind = MemberTypeKind(f, ctx);
  if (kKind == DataTypeKind::kEnum) {
    const EnumTypeInfo* info =
        f.type_name.empty() ? nullptr : ctx.FindEnumType(f.type_name);
    return info != nullptr ? !info->is_4state : !f.is_4state_enum;
  }
  return kKind == DataTypeKind::kEvent ||
         kKind == DataTypeKind::kVirtualInterface ||
         ctx.FindClassType(f.type_name) != nullptr;
}

static Logic4Vec NullMemberBits(const StructFieldInfo& f, Arena& arena) {
  Logic4Vec bits = MakeLogic4VecVal(arena, f.width, 0);
  if (f.type_kind != DataTypeKind::kEvent) return bits;
  for (uint32_t at = 0; at + kEventMemberHandleWidth <= f.width;
       at += kEventMemberHandleWidth) {
    DepositBitField(
        bits, at,
        MakeLogic4VecVal(arena, kEventMemberHandleWidth, kNullEventMember),
        kEventMemberHandleWidth);
  }
  return bits;
}

static void GiveMembersTheirTableValues(Logic4Vec& value,
                                        const StructTypeInfo& layout,
                                        uint32_t base, SimContext& ctx,
                                        Arena& arena) {
  size_t count = layout.is_union ? 1 : layout.fields.size();
  for (size_t i = 0; i < count; ++i) {
    const StructFieldInfo& f = layout.fields[i];
    if (f.nested != nullptr && !f.nested->is_packed) {
      GiveMembersTheirTableValues(value, *f.nested, base + f.bit_offset, ctx,
                                  arena);
    } else if (NonexistentMemberIsZero(f, ctx)) {
      DepositBitField(value, base + f.bit_offset, NullMemberBits(f, arena),
                      f.width);
    }
  }
}

Logic4Vec NonexistentAggregateElement(const StructTypeInfo& layout,
                                      SimContext& ctx, Arena& arena) {
  Logic4Vec value = MakeAllX(arena, layout.total_width);
  GiveMembersTheirTableValues(value, layout, 0, ctx, arena);
  ApplyLayoutInitializers(value, layout, ctx, arena);
  return value;
}

static bool TryContainerElementObject(const Expr* expr, SimContext& ctx,
                                      Arena& arena, Logic4Vec& out) {
  std::string path;
  const Expr* select = SelectUnderMembers(expr, path);
  if (select->kind != ExprKind::kSelect ||
      path.find('.') == std::string::npos) {
    return false;
  }
  const StructTypeInfo* info = ContainerElementLayout(select->base, ctx);
  if (info == nullptr) return false;
  auto read = StructMemberObjectRead(EvalExpr(select, ctx, arena), info, path,
                                     ctx, arena);
  if (!read) return false;
  out = *read;
  return true;
}

bool TryContainerElementMember(const Expr* expr, SimContext& ctx, Arena& arena,
                               Logic4Vec& out) {
  ContainerMember member;
  if (!FindContainerMember(expr, ctx, member))
    return TryContainerElementObject(expr, ctx, arena, out);
  Logic4Vec element = EvalExpr(member.select, ctx, arena);
  out = ReadMemberBits(
      ExtractBitField(arena, element, member.offset, member.field->width),
      *member.field, arena);
  return true;
}

}  // namespace delta
