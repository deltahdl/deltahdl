#include <string>
#include <string_view>

#include "common/arena.h"
#include "elaborator/rtlir.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/unit_scope_items.h"

namespace delta {

static bool PackageDeclaresClass(const PackageDecl* pkg,
                                 std::string_view name) {
  for (const auto* item : pkg->items) {
    if (item->kind == ModuleItemKind::kClassDecl && item->class_decl &&
        item->class_decl->name == name)
      return true;
  }
  return false;
}

static const PackageDecl* FindDesignPackage(const RtlirDesign* design,
                                            std::string_view name) {
  for (const auto* pkg : design->packages) {
    if (pkg->name == name) return pkg;
  }
  return nullptr;
}

static const PackageDecl* PackageDeclaringClass(const RtlirDesign* design,
                                                const PackageDecl* pkg,
                                                std::string_view name) {
  if (PackageDeclaresClass(pkg, name)) return pkg;
  for (const auto* item : pkg->items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& imp = item->import_item;
    if (!imp.is_wildcard && imp.item_name != name) continue;
    const PackageDecl* source = FindDesignPackage(design, imp.package_name);
    if (source != nullptr && PackageDeclaresClass(source, name)) return source;
  }
  return nullptr;
}

static std::string PackageClassKey(const RtlirDesign* design,
                                   const PackageDecl* pkg,
                                   const DataType& type) {
  if (type.kind != DataTypeKind::kNamed || type.type_name.empty()) return {};
  const PackageDecl* owner =
      type.scope_name.empty()
          ? PackageDeclaringClass(design, pkg, type.type_name)
          : FindDesignPackage(design, type.scope_name);
  if (owner == nullptr || !PackageDeclaresClass(owner, type.type_name))
    return {};
  return std::string(owner->name) + "::" + std::string(type.type_name);
}

static std::string BuiltinClassKey(const DataType& type) {
  if (type.kind != DataTypeKind::kNamed) return {};
  if (!type.scope_name.empty() && type.scope_name != "std") return {};
  if (type.type_name != "process" && type.type_name != "weak_reference")
    return {};
  return std::string(type.type_name);
}

void RegisterPackageClassVariables(const RtlirDesign* design, SimContext& ctx,
                                   Arena& arena) {
  for (const auto* pkg : design->packages) {
    for (const auto* item : pkg->items) {
      if (item->kind != ModuleItemKind::kVarDecl) continue;
      const DataType& type =
          DeclaredThroughTypedefs(item->data_type, pkg->name, ctx);
      std::string key = BuiltinClassKey(type);
      if (key.empty()) key = PackageClassKey(design, pkg, type);
      if (key.empty()) key = NestedClassKeyOf(design, type, pkg->name);
      if (key.empty()) continue;
      auto* qname = arena.Create<std::string>(std::string(pkg->name) + "." +
                                              std::string(item->name));
      ctx.SetVariableClassType(*qname, *arena.Create<std::string>(key));
      RecordClassParamActuals(*qname, key, OwnClassActuals(type), ctx);
    }
  }
}

static void RegisterNestedClassVariable(std::string_view name,
                                        const DataType& declared,
                                        std::string_view package,
                                        SimContext& ctx, Arena& arena) {
  const DataType& type = DeclaredThroughTypedefs(declared, package, ctx);
  const ClassTypeInfo* nested =
      NestedClassAlongScopes(type, ctx, arena, package);
  if (nested == nullptr) return;
  ctx.SetVariableClassType(name, nested->name);
  RecordClassParamActuals(name, nested->name, OwnClassActuals(type), ctx);
}

void RegisterNestedClassVariables(const RtlirDesign* design, SimContext& ctx,
                                  Arena& arena) {
  ForEachUnitScope(
      design, arena, [&](const CompilationUnit& unit, std::string_view scope) {
        for (const auto* item : unit.cu_items) {
          if (item->kind != ModuleItemKind::kVarDecl) continue;
          RegisterNestedClassVariable(item->name, item->data_type, {}, ctx,
                                      arena);
          auto* qname = arena.Create<std::string>(std::string(scope) + "." +
                                                  std::string(item->name));
          RegisterNestedClassVariable(*qname, item->data_type, {}, ctx, arena);
        }
      });
  for (const auto* pkg : design->packages) {
    for (const auto* item : pkg->items) {
      if (item->kind != ModuleItemKind::kVarDecl) continue;
      auto* qname = arena.Create<std::string>(std::string(pkg->name) + "." +
                                              std::string(item->name));
      RegisterNestedClassVariable(*qname, item->data_type, pkg->name, ctx,
                                  arena);
    }
  }
}

}  // namespace delta
