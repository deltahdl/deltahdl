#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/eval_callee_declaration.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"

namespace delta {

bool FindMethodAlong(const ClassTypeInfo* cls, std::string_view name,
                     InstanceMethodInfo& info) {
  const std::string kName(name);
  for (; cls != nullptr; cls = cls->parent) {
    auto it = cls->methods.find(kName);
    if (it == cls->methods.end()) continue;
    info.method = it->second;
    info.owner = cls;
    return true;
  }
  return false;
}

ClassTypeInfo* ClassOfScope(const Expr* scope, SimContext& ctx, Arena& arena) {
  if (ClassTypeInfo* spec = ScopeNamedSpecialization(scope, ctx, arena))
    return spec;
  const std::string_view kKey = ScopedClassKey(scope, arena);
  ClassTypeInfo* named = ctx.FindClassType(kKey);
  return named != nullptr ? named : ClassNamedByTypeParam(kKey, ctx, arena);
}

bool ResolveMethodOnRunningObject(std::string_view name, SimContext& ctx,
                                  InstanceMethodInfo& info) {
  ClassObject* self = ctx.CurrentThis();
  if (self == nullptr) return false;
  info.obj = self;
  info.method = self->ResolveVirtualMethod(name, &info.owner);
  if (info.method == nullptr) {
    info.method = self->ResolveMethodForType(
        name, self->LevelRunning(ctx.CurrentMethodClass()), &info.owner);
  }
  return info.method != nullptr;
}

bool ResolveMethodThroughSuper(std::string_view name, SimContext& ctx,
                               InstanceMethodInfo& info) {
  info.obj = ctx.CurrentThis();
  return FindMethodAlong(ClassReachedBySuper(ctx), name, info);
}

bool TryEvalEnclosingStaticCall(const Expr* expr, SimContext& ctx, Arena& arena,
                                Logic4Vec& out) {
  InstanceMethodInfo info;
  if (!FindMethodAlong(ctx.CurrentMethodClass(), expr->callee, info) ||
      !info.method->is_static_method)
    return false;
  out = RunInstanceMethod(info, expr, ctx, arena);
  return true;
}

bool TryEvalEnclosingInstanceCall(const Expr* expr, SimContext& ctx,
                                  Arena& arena, Logic4Vec& out) {
  MethodCallParts parts;
  InstanceMethodInfo info;
  if (ExtractMethodCallParts(expr, parts) ||
      !ResolveMethodOnRunningObject(expr->callee, ctx, info))
    return false;
  out = RunInstanceMethod(info, expr, ctx, arena);
  return true;
}

const ClassTypeInfo* PackageQualifiedClassOf(const Expr* expr, SimContext& ctx,
                                             std::string_view& member) {
  if (!expr->is_scope_resolution) return nullptr;
  const Expr* scope = expr->lhs;
  if (scope->kind != ExprKind::kMemberAccess) return nullptr;
  const ClassTypeInfo* cls =
      ctx.FindClassType(ScopedClassKey(scope, ctx.GetArena()));
  if (cls != nullptr) member = expr->rhs->text;
  return cls;
}

static bool TryLocalStaticMember(const ClassTypeInfo* cls,
                                 std::string_view name, SimContext& ctx,
                                 Logic4Vec& out) {
  const std::string kKey(name);
  auto it = cls->static_properties.find(kKey);
  if (it != cls->static_properties.end()) {
    out = it->second;
    MarkStringProperty(out, cls, name, ctx);
    return true;
  }
  auto eit = cls->enum_members.find(kKey);
  if (eit == cls->enum_members.end()) return false;
  out = ClassEnumLiteral(*cls, eit->first, eit->second, ctx.GetArena());
  return true;
}

bool TryInheritedStaticMember(const ClassTypeInfo* cls, std::string_view name,
                              SimContext& ctx, Logic4Vec& out) {
  for (const auto* t = cls; t != nullptr; t = t->parent) {
    if (TryLocalStaticMember(t, name, ctx, out)) return true;
  }
  return false;
}

bool TryPackageClassStaticMember(const Expr* expr, SimContext& ctx,
                                 Logic4Vec& out) {
  std::string_view member;
  const ClassTypeInfo* cls = PackageQualifiedClassOf(expr, ctx, member);
  if (cls == nullptr) return false;
  return TryInheritedStaticMember(cls, member, ctx, out);
}

const ClassTypeInfo* AncestorLevelNamedBy(const ClassObject* self,
                                          const Expr* access, SimContext& ctx,
                                          Arena& arena) {
  if (self == nullptr || !access->is_scope_resolution) return nullptr;
  const ClassTypeInfo* level =
      self->LevelOf(ctx.FindClassType(ScopedClassKey(access->lhs, arena)));
  const ClassTypeInfo::PropertyInfo* prop =
      level != nullptr ? level->FindProperty(access->rhs->text) : nullptr;
  return prop != nullptr && !prop->is_static ? level : nullptr;
}

bool TryAncestorPropertyRead(const Expr* access, SimContext& ctx, Arena& arena,
                             Logic4Vec& out) {
  ClassObject* self = ctx.CurrentThis();
  const ClassTypeInfo* level = AncestorLevelNamedBy(self, access, ctx, arena);
  if (level == nullptr) return false;
  out = self->GetPropertyForType(access->rhs->text, level, arena);
  MarkStringProperty(out, level, access->rhs->text, ctx);
  return true;
}

}  // namespace delta
