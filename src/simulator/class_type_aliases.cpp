#include "simulator/class_type_aliases.h"

#include <cstddef>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "elaborator/rtlir.h"
#include "parser/ast_class.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/sim_context.h"

namespace delta {

static ClassTypeInfo* ClassNamedByDesignTypedef(std::string_view alias,
                                                ClassTypeInfo* target,
                                                SimContext& ctx, Arena& arena) {
  const DataType* declared = ctx.FindTypeDeclaration(alias);
  for (size_t hops = 0;
       declared != nullptr && declared->kind == DataTypeKind::kNamed &&
       declared->type_params.empty() && hops < ctx.TypeDeclarationCount();
       ++hops) {
    declared = ctx.FindTypeDeclaration(declared->type_name);
  }
  if (declared == nullptr || declared->kind != DataTypeKind::kNamed ||
      declared->type_params.empty()) {
    return target;
  }
  return SpecializationOf(target, declared->type_params, ctx, arena);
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

static ClassTypeInfo* RegisterClassTypeAlias(std::string_view alias,
                                             SimContext& ctx, Arena& arena) {
  const DataType* declared = ctx.FindTypeDeclaration(alias);
  ClassTypeInfo* named = nullptr;
  if (declared != nullptr) named = NestedClassNamedBy(*declared, ctx, arena);
  if (named != nullptr) {
    named = SpecializationOf(named, OwnClassActuals(*declared), ctx, arena);
  } else if (ClassTypeInfo* cls =
                 ctx.FindClassType(ctx.FindTypeTarget(alias))) {
    named = ClassNamedByDesignTypedef(alias, cls, ctx, arena);
  }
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

static ClassTypeInfo* ClassWrittenIn(const ClassTypeInfo& holder,
                                     std::string_view package,
                                     const DataType& written, SimContext& ctx,
                                     Arena& arena) {
  const std::string kName(written.type_name);
  const bool kBare = written.scope_name.empty();
  const std::string kScoped =
      std::string(kBare ? holder.name : written.scope_name) + "::" + kName;
  if (!package.empty()) {
    const std::string kPackage = std::string(package) + "::";
    if (ClassTypeInfo* own = ClassNamed(kPackage + kScoped, ctx, arena))
      return own;
    ClassTypeInfo* beside =
        kBare ? ClassNamed(kPackage + kName, ctx, arena) : nullptr;
    if (beside != nullptr) return beside;
  }
  ClassTypeInfo* scoped = ClassNamed(kScoped, ctx, arena);
  return scoped != nullptr ? scoped : ClassNamed(kName, ctx, arena);
}

static ClassTypeInfo* ClassNamedByTypedef(const DataType& target,
                                          const ClassTypeInfo* holder,
                                          std::string_view package,
                                          SimContext& ctx, Arena& arena) {
  if (target.kind != DataTypeKind::kNamed) return nullptr;
  ClassTypeInfo* generic = ClassWrittenIn(*holder, package, target, ctx, arena);
  if (generic == nullptr) return nullptr;
  ctx.PushMethodClass(holder);
  ClassTypeInfo* spec = SpecializationOf(
      generic, ActualsUnderSpecialization(holder, target.type_params, ctx), ctx,
      arena);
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
  ClassTypeInfo* cls = ClassNamedByTypedef(member.typedef_item->typedef_type,
                                           info, package, ctx, arena);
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

void RegisterClassTypeAliases(const RtlirDesign* design, SimContext& ctx,
                              Arena& arena) {
  for (const auto& [kAlias, kTarget] : design->type_targets) {
    if (ctx.FindClassType(kAlias) == nullptr)
      RegisterClassTypeAlias(kAlias, ctx, arena);
  }
  for (ClassTypeInfo* info : ctx.RegisteredClassTypes())
    RegisterClassScopeTypedefAliases(info, ctx, arena);
}

}  // namespace delta
