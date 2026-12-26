#include "simulator/virtual_interface.h"

#include <cstdint>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_semaphore.h"
#include "simulator/evaluation.h"
#include "simulator/operand_type.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

bool DeclaresAVirtualInterface(const DataType& type, const SimContext& ctx) {
  if (type.kind == DataTypeKind::kVirtualInterface) return true;
  if (type.kind != DataTypeKind::kNamed) return false;
  std::string key =
      type.scope_name.empty()
          ? std::string(type.type_name)
          : std::string(type.scope_name) + "::" + std::string(type.type_name);
  return ctx.FindTypeKind(key) == DataTypeKind::kVirtualInterface;
}

static bool DeclaresVirtualInterfaces(const ClassTypeInfo& scope,
                                      std::string_view name) {
  const ClassTypeInfo::PropertyInfo* prop = scope.FindProperty(name);
  return prop != nullptr && prop->is_virtual_interface;
}

static bool HoldsAVirtualInterface(const ClassTypeInfo& scope,
                                   std::string_view name) {
  return DeclaresVirtualInterfaces(scope, name) &&
         !scope.FindProperty(name)->is_unpacked_array;
}

static VirtualInterfaceBase StaticPropertyBase(const ClassTypeInfo& scope,
                                               std::string_view name) {
  const ClassTypeInfo* declaring = scope.StaticPropertyDeclarer(name);
  if (declaring == nullptr || !HoldsAVirtualInterface(*declaring, name))
    return {};
  return {.is_virtual_interface = true,
          .handle = declaring->static_properties.find(std::string(name))
                        ->second.ToUint64()};
}

static uint64_t InstancePropertyHandle(const ClassObject& self,
                                       const ClassTypeInfo* method_cls,
                                       std::string_view name, Arena& arena) {
  Logic4Vec held = method_cls != nullptr
                       ? self.GetPropertyForType(name, method_cls, arena)
                       : self.GetProperty(name, arena);
  return held.ToUint64();
}

static VirtualInterfaceBase PropertyBase(const ClassTypeInfo& scope,
                                         const ClassObject& self,
                                         const ClassTypeInfo* method_cls,
                                         std::string_view name, Arena& arena) {
  if (!HoldsAVirtualInterface(scope, name)) return {};
  if (scope.FindProperty(name)->is_static)
    return StaticPropertyBase(scope, name);
  return {.is_virtual_interface = true,
          .handle = InstancePropertyHandle(self, method_cls, name, arena)};
}

static bool NamesAContainer(std::string_view name, SimContext& ctx) {
  return ctx.FindArrayInfo(name) != nullptr || ctx.FindQueue(name) != nullptr ||
         ctx.FindAssocArray(name) != nullptr;
}

static VirtualInterfaceBase RunningPropertyBase(std::string_view name,
                                                SimContext& ctx, Arena& arena) {
  const ClassTypeInfo* method_cls = ctx.CurrentMethodClass();
  if (method_cls == nullptr) return {};
  const ClassObject* self = ctx.CurrentThis();
  return self != nullptr
             ? PropertyBase(*method_cls, *self, method_cls, name, arena)
             : StaticPropertyBase(*method_cls, name);
}

static VirtualInterfaceBase BaseOfName(std::string_view name, SimContext& ctx,
                                       Arena& arena) {
  if (ClassMemberHides(name, ctx)) return RunningPropertyBase(name, ctx, arena);
  if (const Variable* var = ctx.FindVariable(name); var != nullptr) {
    if (!var->is_virtual_interface || NamesAContainer(name, ctx)) return {};
    return {.is_virtual_interface = true, .handle = var->value.ToUint64()};
  }
  if (!NamesStorageKey(name) || ctx.ResolveInstanceScope(name).empty())
    return {};
  return {.is_virtual_interface = true,
          .handle = ctx.VirtualInterfaceHandle(StorageKeyOrName(name))};
}

static const ClassObject* ObjectOf(const Expr* e, SimContext& ctx,
                                   Arena& arena) {
  if (NamesTheRunningObject(e)) return ctx.CurrentThis();
  return ctx.GetClassObject(EvalExpr(e, ctx, arena).ToUint64());
}

static VirtualInterfaceBase ClassScopedBase(const Expr* base, SimContext& ctx,
                                            Arena& arena) {
  const ClassObject* self = ctx.CurrentThis();
  const std::string_view kName = base->rhs->text;
  if (const ClassTypeInfo* level = AncestorLevelNamedBy(self, base, ctx, arena))
    return PropertyBase(*level, *self, level, kName, arena);
  if (const ClassTypeInfo* cls = ClassNamedByScope(base->lhs, ctx))
    return StaticPropertyBase(*cls, kName);
  return BaseOfName(ScopedOrBareTargetKey(base, arena), ctx, arena);
}

static bool HoldVirtualInterfaces(const Expr* e, SimContext& ctx, Arena& arena);

static bool ReturnsVirtualInterfaces(const Expr* call, SimContext& ctx,
                                     Arena& arena) {
  const CalledFunction kCalled = CalledFunctionOf(call, ctx, arena);
  if (const ModuleItem* func = kCalled.func) {
    const DataType& type = func->return_array_dims.empty()
                               ? func->return_type
                               : func->return_array_elem_type;
    return DeclaresAVirtualInterface(
        ClassDeclaredType(type, kCalled.owner, ctx), ctx);
  }
  return SelectsNamedMember(call->lhs) &&
         GivesElementsOfReceiver(call->lhs->rhs->text) &&
         HoldVirtualInterfaces(call->lhs->lhs, ctx, arena);
}

static bool ContainerHoldsVirtualInterfaces(std::string_view name,
                                            SimContext& ctx) {
  if (const ArrayInfo* array = ctx.FindArrayInfo(name))
    return array->holds_virtual_interfaces;
  if (const QueueObject* queue = ctx.FindQueue(name))
    return queue->holds_virtual_interfaces;
  const AssocArrayObject* assoc = ctx.FindAssocArray(name);
  return assoc != nullptr && assoc->holds_virtual_interfaces;
}

static bool HoldsVirtualInterfaces(std::string_view name, SimContext& ctx) {
  const Variable* var = ctx.FindVariable(name);
  return var != nullptr ? var->is_virtual_interface
                        : ContainerHoldsVirtualInterfaces(name, ctx);
}

static bool HoldVirtualInterfaces(const Expr* e, SimContext& ctx,
                                  Arena& arena) {
  while (e->kind == ExprKind::kSelect) e = e->base;
  if (e->kind == ExprKind::kCall)
    return ReturnsVirtualInterfaces(e, ctx, arena);
  if (e->kind == ExprKind::kIdentifier) {
    const ClassTypeInfo* running = ctx.CurrentMethodClass();
    return running != nullptr && ClassMemberHides(e->text, ctx)
               ? DeclaresVirtualInterfaces(*running, e->text)
               : HoldsVirtualInterfaces(e->text, ctx);
  }
  if (e->kind != ExprKind::kMemberAccess) return false;
  const ClassTypeInfo* cls = e->is_scope_resolution
                                 ? ClassNamedByScope(e->lhs, ctx)
                                 : DeclaredClassOfHandle(e->lhs, ctx);
  if (cls != nullptr) return DeclaresVirtualInterfaces(*cls, e->rhs->text);
  if (e->is_scope_resolution) {
    return HoldsVirtualInterfaces(ScopedOrBareTargetKey(e, arena), ctx);
  }
  if (const StructFieldInfo* field = StructMemberField(e, ctx))
    return HoldsMemberOfKind(field, DataTypeKind::kVirtualInterface);
  const Variable* member = FindMemberAccessVariable(e, ctx, arena);
  return member != nullptr && member->is_virtual_interface;
}

static VirtualInterfaceBase EvaluatedBase(const Expr* base, SimContext& ctx,
                                          Arena& arena) {
  if (!HoldVirtualInterfaces(base, ctx, arena) ||
      ArrayOperandOf(base, ctx).dims != 0) {
    return {};
  }
  const Logic4Vec kHeld = EvalExpr(base, ctx, arena);
  return {.is_virtual_interface = true,
          .handle = kHeld.IsKnown() ? kHeld.ToUint64() : kNullVirtualInterface};
}

static VirtualInterfaceBase MemberBase(const Expr* access, SimContext& ctx,
                                       Arena& arena) {
  const ClassTypeInfo* declared = DeclaredClassOfHandle(access->lhs, ctx);
  if (declared == nullptr) return EvaluatedBase(access, ctx, arena);
  if (!HoldsAVirtualInterface(*declared, access->rhs->text)) return {};
  const ClassObject* holder = ObjectOf(access->lhs, ctx, arena);
  if (holder == nullptr) return {};
  const ClassTypeInfo* level = ClassSearchedThrough(access, *holder, ctx);
  return PropertyBase(*level, *holder, level, access->rhs->text, arena);
}

VirtualInterfaceBase ResolveVirtualInterfaceBaseExpr(const Expr* base,
                                                     SimContext& ctx,
                                                     Arena& arena) {
  if (base->kind == ExprKind::kIdentifier)
    return BaseOfName(base->text, ctx, arena);
  if (base->kind != ExprKind::kMemberAccess)
    return EvaluatedBase(base, ctx, arena);
  return base->is_scope_resolution ? ClassScopedBase(base, ctx, arena)
                                   : MemberBase(base, ctx, arena);
}

std::string VirtualInterfaceComponentName(uint64_t handle,
                                          std::string_view field,
                                          const SimContext& ctx) {
  std::string_view scope = ctx.VirtualInterfaceScope(handle);
  if (scope.empty()) return {};
  std::string name(scope);
  name += '.';
  name += field;
  return name;
}

static bool NamesAnInterfacePort(std::string_view name, SimContext& ctx) {
  const std::string kKey = ctx.ActiveInstancePrefix() + std::string(name);
  const std::string kMarked = std::string(kStorageKeyMark) + kKey;
  if (const ArrayInfo* array = ctx.FindArrayInfo(name)) {
    const auto kLow = static_cast<int32_t>(array->lo);
    const std::string kElement = kKey + "[" + std::to_string(kLow) + "]";
    return array == ctx.FindArrayInfo(kMarked) &&
           !ctx.FindInterfacePortInstance(kElement).empty();
  }
  return ctx.FindVariable(name) == ctx.FindVariable(kMarked) &&
         !ctx.FindInterfacePortInstance(kKey).empty();
}

static bool PathHeadHoldsStorage(const Expr* expr, SimContext& ctx) {
  const Expr* head = expr;
  while (head->kind == ExprKind::kSelect ||
         head->kind == ExprKind::kMemberAccess) {
    head = head->kind == ExprKind::kSelect ? head->base : head->lhs;
  }
  if (head->kind != ExprKind::kIdentifier) return true;
  if (ClassScopeDeclares(head->text, ctx)) return true;
  if (NamesAnInterfacePort(head->text, ctx)) return false;
  return ctx.FindVariable(head->text) != nullptr ||
         ctx.FindArrayInfo(head->text) != nullptr;
}

bool TryInterfaceInstancePathHandle(const Expr* expr, SimContext& ctx,
                                    Arena& arena, Logic4Vec& out) {
  if (PathHeadHoldsStorage(expr, ctx)) return false;
  std::string path = EvaluatedHierarchicalPath(expr, ctx, arena);
  if (path.empty()) return false;
  std::string scope = ctx.ResolveInstanceScope(path);
  if (scope.empty()) return false;
  out = MakeLogic4VecVal(arena, 64, ctx.VirtualInterfaceHandle(scope));
  return true;
}

void ReportNullVirtualInterface(SourceLoc loc, SimContext& ctx) {
  if (ctx.FinishRequested()) return;
  ctx.GetDiag().Error(loc, "reference through a null virtual interface",
                      Subclause("25.9"));
  ctx.RequestFinish();
}

}  // namespace delta
