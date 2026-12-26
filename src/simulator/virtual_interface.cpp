#include "simulator/virtual_interface.h"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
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

static bool HoldsAVirtualInterface(const ClassTypeInfo& scope,
                                   std::string_view name) {
  const ClassTypeInfo::PropertyInfo* prop = scope.FindProperty(name);
  return prop != nullptr && prop->is_virtual_interface;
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

static VirtualInterfaceBase BaseOfName(std::string_view name, SimContext& ctx,
                                       Arena& arena) {
  if (const Variable* var = ctx.FindVariable(name); var != nullptr) {
    if (!var->is_virtual_interface || NamesAContainer(name, ctx)) return {};
    return {.is_virtual_interface = true, .handle = var->value.ToUint64()};
  }
  const ClassTypeInfo* method_cls = ctx.CurrentMethodClass();
  if (method_cls == nullptr) return {};
  const ClassObject* self = ctx.CurrentThis();
  return self != nullptr
             ? PropertyBase(*method_cls, *self, method_cls, name, arena)
             : StaticPropertyBase(*method_cls, name);
}

static bool HoldsAClassHandle(const ClassTypeInfo* type, std::string_view name,
                              SimContext& ctx) {
  std::string_view class_name = MemberClassTypeName(type, name);
  return !class_name.empty() && ctx.FindClassType(class_name) != nullptr;
}

static const ClassObject* ObjectOfName(std::string_view name, SimContext& ctx,
                                       Arena& arena) {
  if (name == "this" || name == "super") return ctx.CurrentThis();
  if (const Variable* var = ctx.FindVariable(name); var != nullptr) {
    if (var->is_virtual_interface || ctx.GetVariableClassType(name).empty())
      return nullptr;
    return ctx.GetClassObject(var->value.ToUint64());
  }
  const ClassObject* self = ctx.CurrentThis();
  const ClassTypeInfo* running = ctx.CurrentMethodClass();
  if (self == nullptr ||
      !HoldsAClassHandle(self->LevelRunning(running), name, ctx))
    return nullptr;
  return ctx.GetClassObject(
      InstancePropertyHandle(*self, running, name, arena));
}

static const ClassObject* ObjectOf(const Expr* e, SimContext& ctx,
                                   Arena& arena) {
  if (e->kind == ExprKind::kIdentifier)
    return ObjectOfName(e->text, ctx, arena);
  if (e->kind != ExprKind::kMemberAccess || e->is_scope_resolution)
    return nullptr;
  const ClassObject* holder = ObjectOf(e->lhs, ctx, arena);
  if (holder == nullptr || !HoldsAClassHandle(holder->type, e->rhs->text, ctx))
    return nullptr;
  return ctx.GetClassObject(
      InstancePropertyHandle(*holder, nullptr, e->rhs->text, arena));
}

static VirtualInterfaceBase SelectedElementBase(const Expr* select,
                                                SimContext& ctx, Arena& arena) {
  if (select->index_end != nullptr) return {};
  const Expr* container = select->base;
  while (container->kind == ExprKind::kSelect) container = container->base;
  VirtualInterfaceBase base;
  const Variable* var = container->kind == ExprKind::kIdentifier
                            ? ctx.FindVariable(container->text)
                            : nullptr;
  base.is_virtual_interface =
      var != nullptr ? var->is_virtual_interface
                     : ResolveVirtualInterfaceBaseExpr(container, ctx, arena)
                           .is_virtual_interface;
  if (!base.is_virtual_interface) return base;
  Logic4Vec element = EvalExpr(select, ctx, arena);
  base.handle = element.IsKnown() ? element.ToUint64() : kNullVirtualInterface;
  return base;
}

static VirtualInterfaceBase ClassScopedBase(const Expr* base, SimContext& ctx,
                                            Arena& arena) {
  const ClassObject* self = ctx.CurrentThis();
  const std::string_view kName = base->rhs->text;
  if (const ClassTypeInfo* level = AncestorLevelNamedBy(self, base, ctx, arena))
    return PropertyBase(*level, *self, level, kName, arena);
  const ClassTypeInfo* cls =
      ctx.FindClassType(ScopedClassKey(base->lhs, arena));
  return cls != nullptr ? StaticPropertyBase(*cls, kName)
                        : VirtualInterfaceBase{};
}

static VirtualInterfaceBase StructMemberBase(const Expr* access,
                                             SimContext& ctx, Arena& arena) {
  if (!HoldsMemberOfKind(StructMemberField(access, ctx),
                         DataTypeKind::kVirtualInterface)) {
    return {};
  }
  return {true, EvalExpr(access, ctx, arena).ToUint64()};
}

VirtualInterfaceBase ResolveVirtualInterfaceBaseExpr(const Expr* base,
                                                     SimContext& ctx,
                                                     Arena& arena) {
  if (base->kind == ExprKind::kIdentifier) {
    return BaseOfName(base->text, ctx, arena);
  }
  if (base->kind == ExprKind::kSelect) {
    return SelectedElementBase(base, ctx, arena);
  }
  if (base->kind != ExprKind::kMemberAccess) return {};
  if (base->is_scope_resolution) return ClassScopedBase(base, ctx, arena);
  const ClassObject* holder = ObjectOf(base->lhs, ctx, arena);
  if (holder == nullptr) return StructMemberBase(base, ctx, arena);
  const ClassTypeInfo* method_cls =
      holder == ctx.CurrentThis() ? ctx.CurrentMethodClass() : nullptr;
  if (method_cls != nullptr && base->lhs->kind == ExprKind::kIdentifier &&
      base->lhs->text == "super") {
    method_cls = method_cls->parent;
  }
  const ClassTypeInfo* scope =
      method_cls != nullptr ? method_cls : holder->type;
  return PropertyBase(*scope, *holder, method_cls, base->rhs->text, arena);
}

VirtualInterfaceBase ResolveVirtualInterfaceInnerPath(const Expr* expr,
                                                      SimContext& ctx,
                                                      Arena& arena,
                                                      std::string& field) {
  for (const Expr* node = expr->lhs;
       node->kind == ExprKind::kMemberAccess && !node->is_scope_resolution;
       node = node->lhs) {
    VirtualInterfaceBase base =
        ResolveVirtualInterfaceBaseExpr(node->lhs, ctx, arena);
    if (!base.is_virtual_interface) continue;
    const size_t kHead = HierarchicalReferenceName(node->lhs).size();
    field = HierarchicalReferenceName(expr).substr(kHead + 1);
    return base;
  }
  return {};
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

std::string VirtualInterfaceComponentReached(const Expr* access,
                                             SimContext& ctx, Arena& arena) {
  std::string field(access->rhs->text);
  VirtualInterfaceBase base =
      ResolveVirtualInterfaceBaseExpr(access->lhs, ctx, arena);
  if (!base.is_virtual_interface)
    base = ResolveVirtualInterfaceInnerPath(access, ctx, arena, field);
  return VirtualInterfaceComponentName(base.handle, field, ctx);
}

static bool PathHeadHoldsStorage(const Expr* expr, SimContext& ctx) {
  const Expr* head = expr;
  while (head->kind == ExprKind::kSelect ||
         head->kind == ExprKind::kMemberAccess) {
    head = head->kind == ExprKind::kSelect ? head->base : head->lhs;
  }
  if (head->kind != ExprKind::kIdentifier) return true;
  return ctx.FindVariable(head->text) != nullptr ||
         ctx.FindArrayInfo(head->text) != nullptr ||
         ClassScopeDeclares(head->text, ctx);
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
  ctx.GetDiag().Error(loc, "reference through a null virtual interface",
                      Subclause("25.9"));
  ctx.RequestFinish();
}

}  // namespace delta
