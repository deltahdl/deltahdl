#include "simulator/class_type_aliases.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/unit_scopes.h"

namespace delta {

static bool IsVisibleAtTheRoot(std::string_view name, const ModuleItem* written,
                               SimContext& ctx) {
  const bool kIsImportedByTheUnit =
      UnitScopes::IsUnitScope(ctx.TypedefScope(written)) &&
      ctx.IsImportedName(name);
  return (kIsImportedByTheUnit || ctx.IsTypedefOfTop(written)) &&
         ctx.FindVariable(name) != nullptr;
}

static bool CallsAKnownFunction(const Expr& call, const ModuleItem* written,
                                SimContext& ctx, Arena& arena) {
  if (call.lhs->kind == ExprKind::kMemberAccess)
    return call.lhs->is_scope_resolution ||
           IsVisibleAtTheRoot(call.lhs->lhs->text, written, ctx);
  InstanceMethodInfo method;
  return FindMethodAlong(ctx.CurrentMethodClass(), call.callee, method) ||
         FindCalledLet(&call, ctx, arena) != nullptr ||
         FindSubroutineTarget(&call, ctx, arena).func != nullptr;
}

static bool IsReadable(const Expr* e, const ModuleItem* written,
                       SimContext& ctx, Arena& arena) {
  if (e == nullptr || e->kind == ExprKind::kTypeRef) return true;
  const auto kCanRead = [&](const Expr* part) {
    return IsReadable(part, written, ctx, arena);
  };
  if (e->kind == ExprKind::kIdentifier)
    return ctx.FindTypeDeclaration(e->text) != nullptr ||
           ClassScopeDeclares(e->text, ctx) ||
           ctx.FindInPackageScope(e->text) != nullptr ||
           IsVisibleAtTheRoot(e->text, written, ctx);
  if (e->kind == ExprKind::kMemberAccess)
    return e->is_scope_resolution || kCanRead(e->lhs);
  if (e->kind == ExprKind::kCall)
    return CallsAKnownFunction(*e, written, ctx, arena) &&
           std::ranges::all_of(e->args, kCanRead);
  return !AnyExprChild(e, [&](const Expr* child) { return !kCanRead(child); });
}

static ClassTypeInfo* SpecializationOfTypedef(
    ClassTypeInfo* generic, const std::vector<DataType>& actuals,
    const ModuleItem* written, SimContext& ctx, Arena& arena) {
  const std::string_view kScope = ctx.TypedefScope(written);
  if (!kScope.empty()) ctx.PushScope(kScope);
  ClassTypeInfo* spec = SpecializationReading(
      generic, actuals,
      [&](Expr* bound) {
        return ctx.IsOfTheCompleteTop(written) ||
                       IsReadable(bound, written, ctx, arena)
                   ? WrittenBound(bound, ctx, arena)
                   : bound;
      },
      ctx, arena);
  if (!kScope.empty()) ctx.PopScope();
  return spec;
}

static ClassTypeInfo* ClassNamedByDesignTypedef(std::string_view alias,
                                                ClassTypeInfo* target,
                                                SimContext& ctx, Arena& arena) {
  const ModuleItem* written = ctx.FindTypedefItem(alias);
  for (size_t hops = 0; written != nullptr &&
                        written->typedef_type.kind == DataTypeKind::kNamed &&
                        written->typedef_type.type_params.empty() &&
                        hops < ctx.TypeDeclarationCount();
       ++hops) {
    written = ctx.FindTypedefItem(written->typedef_type.type_name);
  }
  if (written == nullptr ||
      written->typedef_type.kind != DataTypeKind::kNamed ||
      written->typedef_type.type_params.empty()) {
    return target;
  }
  return SpecializationOfTypedef(target, written->typedef_type.type_params,
                                 written, ctx, arena);
}

static ClassTypeInfo* NestedClassNamedBy(const DataType& declared,
                                         SimContext& ctx, Arena& arena) {
  if (ClassTypeInfo* nested = NestedClassAlongScopes(declared, ctx, arena))
    return nested;
  if (declared.kind != DataTypeKind::kNamed || declared.scope_name.empty() ||
      ctx.FindClassType(declared.scope_name) == nullptr)
    return nullptr;
  return ctx.FindClassType(std::string(declared.scope_name) +
                           "::" + std::string(declared.type_name));
}

static ClassTypeInfo* ClassOfDesignTypedef(std::string_view alias,
                                           SimContext& ctx, Arena& arena) {
  const DataType* declared = ctx.FindTypeDeclaration(alias);
  ClassTypeInfo* nested =
      declared == nullptr ? nullptr : NestedClassNamedBy(*declared, ctx, arena);
  if (nested != nullptr)
    return SpecializationOfTypedef(nested, OwnClassActuals(*declared),
                                   ctx.FindTypedefItem(alias), ctx, arena);
  ClassTypeInfo* cls = ctx.FindClassType(ctx.FindTypeTarget(alias));
  return cls == nullptr ? nullptr
                        : ClassNamedByDesignTypedef(alias, cls, ctx, arena);
}

static ClassTypeInfo* RegisterClassTypeAlias(std::string_view alias,
                                             SimContext& ctx, Arena& arena) {
  ClassTypeInfo* named = ClassOfDesignTypedef(alias, ctx, arena);
  if (named != nullptr)
    ctx.RegisterClassType(*arena.Create<std::string>(alias), named);
  return named;
}

static ClassTypeInfo* ClassOfTarget(std::string_view alias, SimContext& ctx,
                                    Arena& arena) {
  return ctx.FindTypeTarget(alias).empty()
             ? nullptr
             : RegisterClassTypeAlias(alias, ctx, arena);
}

ClassTypeInfo* ClassNamed(std::string_view name, SimContext& ctx,
                          Arena& arena) {
  ClassTypeInfo* named = ctx.FindClassType(name);
  if (named == nullptr) named = ClassOfTarget(name, ctx, arena);
  if (named != nullptr) return named;
  for (std::string& key : ctx.PackageFrameKeys(name)) {
    named = ClassOfTarget(key.replace(key.find('.'), 1, "::"), ctx, arena);
    if (named != nullptr) break;
  }
  return named;
}

static ClassTypeInfo* ClassSeenFrom(const ClassTypeInfo& holder,
                                    std::string_view package,
                                    std::string_view name, SimContext& ctx,
                                    Arena& arena) {
  const std::string kOutermost =
      package.empty() ? std::string() : std::string(package) + "::";
  for (const ClassTypeInfo* scope = &holder; scope != nullptr;
       scope = scope->enclosing) {
    const std::string kKey =
        std::format("{}{}::{}", kOutermost, scope->name, name);
    if (ClassTypeInfo* nested = ClassNamed(kKey, ctx, arena)) return nested;
  }
  return ClassNamed(kOutermost + std::string(name), ctx, arena);
}

static ClassTypeInfo* ClassInScope(const DataType& written,
                                   std::string_view package, SimContext& ctx,
                                   Arena& arena) {
  const std::string kScoped =
      std::format("{}::{}", written.scope_name, written.type_name);
  ClassTypeInfo* own =
      package.empty()
          ? nullptr
          : ClassNamed(std::format("{}::{}", package, kScoped), ctx, arena);
  if (own == nullptr) own = ClassNamed(kScoped, ctx, arena);
  return own != nullptr ? own : ClassNamed(written.type_name, ctx, arena);
}

static ClassTypeInfo* ClassWrittenIn(const ClassTypeInfo& holder,
                                     std::string_view package,
                                     const DataType& written, SimContext& ctx,
                                     Arena& arena) {
  if (!written.scope_name.empty())
    return ClassInScope(written, package, ctx, arena);
  ClassTypeInfo* seen =
      package.empty()
          ? nullptr
          : ClassSeenFrom(holder, package, written.type_name, ctx, arena);
  return seen != nullptr
             ? seen
             : ClassSeenFrom(holder, {}, written.type_name, ctx, arena);
}

static ClassTypeInfo* ClassNamedByTypedef(const ModuleItem* written,
                                          const ClassTypeInfo* holder,
                                          std::string_view package,
                                          SimContext& ctx, Arena& arena) {
  const DataType& target = written->typedef_type;
  if (target.kind != DataTypeKind::kNamed) return nullptr;
  ClassTypeInfo* generic = ClassWrittenIn(*holder, package, target, ctx, arena);
  if (generic == nullptr) return nullptr;
  ctx.PushMethodClass(holder);
  ClassTypeInfo* spec = SpecializationOfTypedef(
      generic, ActualsUnderSpecialization(holder, target.type_params, ctx),
      written, ctx, arena);
  ctx.PopMethodClass();
  return spec;
}

static bool LacksItsActuals(const ClassTypeInfo& registered) {
  return registered.param_actuals == nullptr && registered.decl != nullptr &&
         !registered.decl->params.empty();
}

static void RegisterClassTypedefAlias(const ClassMember& member,
                                      const ClassTypeInfo* info,
                                      std::string_view package, SimContext& ctx,
                                      Arena& arena) {
  auto* alias = arena.Create<std::string>(package);
  if (!package.empty()) alias->append("::");
  alias->append(info->name).append("::").append(member.name);
  const ClassTypeInfo* registered = ctx.FindClassType(*alias);
  if (registered != nullptr && !LacksItsActuals(*registered)) return;
  ClassTypeInfo* cls =
      ClassNamedByTypedef(member.typedef_item, info, package, ctx, arena);
  if (cls != nullptr) ctx.RegisterClassType(*alias, cls);
}

void RegisterClassScopeTypedefAliases(ClassTypeInfo* info, SimContext& ctx,
                                      Arena& arena) {
  if (info->decl == nullptr) return;
  for (const ClassMember* member : info->decl->members) {
    if (member->kind != ClassMemberKind::kTypedef) {
      continue;
    }
    if (!member->typedef_item->unpacked_dims.empty()) continue;
    RegisterClassTypedefAlias(*member, info, {}, ctx, arena);
    if (!info->package.empty())
      RegisterClassTypedefAlias(*member, info, info->package, ctx, arena);
  }
}

void RegisterNestedClassAliases(const ClassTypeInfo& outer, SimContext& ctx,
                                Arena& arena) {
  for (const ClassMember* member : outer.decl->members) {
    if (member->kind != ClassMemberKind::kClassDecl) continue;
    ClassTypeInfo* nested =
        ctx.NestedClassType(&outer, member->nested_class->name);
    RegisterClassScopeTypedefAliases(nested, ctx, arena);
    RegisterNestedClassAliases(*nested, ctx, arena);
  }
}

void RegisterClassTypeAliases(const RtlirDesign* design, TypedefPlace place,
                              SimContext& ctx, Arena& arena) {
  for (const auto& [kAlias, kTarget] : design->type_targets) {
    const bool kIsInTheTop = ctx.IsTypedefOfTop(ctx.FindTypedefItem(kAlias));
    if (kIsInTheTop && place == TypedefPlace::kOutsideTheTop) continue;
    if (!kIsInTheTop && place == TypedefPlace::kInTheTop) continue;
    if (ctx.FindClassType(kAlias) == nullptr)
      RegisterClassTypeAlias(kAlias, ctx, arena);
  }
  if (place == TypedefPlace::kInTheTop) return;
  for (ClassTypeInfo* info : ctx.RegisteredClassTypes())
    RegisterClassScopeTypedefAliases(info, ctx, arena);
}

}  // namespace delta
