#include "elaborator/attached_call_target.h"

#include <algorithm>
#include <string_view>
#include <vector>

#include "elaborator/assertion_walk.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

bool IsSubroutineKind(ModuleItemKind kind) {
  return kind == ModuleItemKind::kTaskDecl ||
         kind == ModuleItemKind::kFunctionDecl ||
         kind == ModuleItemKind::kDpiImport;
}

const ModuleItem* SubroutineAmong(const std::vector<ModuleItem*>& items,
                                  std::string_view name) {
  const auto kFound =
      std::ranges::find_if(items, [name](const ModuleItem* item) {
        return item->name == name && IsSubroutineKind(item->kind);
      });
  return kFound == items.end() ? nullptr : *kFound;
}

const std::vector<ModuleItem*>& PackageItems(const CompilationUnit& unit,
                                             std::string_view name) {
  static const std::vector<ModuleItem*> kNone;
  for (const PackageDecl* package : unit.packages) {
    if (package->name == name) return package->items;
  }
  return kNone;
}

CallTarget TargetAmong(const std::vector<ModuleItem*>& items, SiteKind kind,
                       std::string_view name) {
  return {.subroutine = SubroutineAmong(items, name),
          .owner = nullptr,
          .site = {.items = &items,
                   .end = items.size(),
                   .kind = kind,
                   .outer = nullptr,
                   .actuals = nullptr}};
}

CallTarget ImportedSubroutine(const std::vector<ModuleItem*>& items,
                              std::string_view name,
                              const CompilationUnit& unit) {
  for (const ModuleItem* item : items) {
    const ImportItem& spec = item->import_item;
    if (item->kind != ModuleItemKind::kImportDecl ||
        (!spec.is_wildcard && spec.item_name != name)) {
      continue;
    }
    const CallTarget kFound = TargetAmong(PackageItems(unit, spec.package_name),
                                          SiteKind::kPackage, name);
    if (kFound.subroutine != nullptr) return kFound;
  }
  return {};
}

CallTarget MethodOf(const ClassDecl* cls, std::string_view name,
                    const CompilationUnit& unit) {
  for (; cls != nullptr; cls = FindBaseClass(cls, &unit)) {
    for (const ClassMember* member : cls->members) {
      if (member->kind == ClassMemberKind::kMethod && member->name == name) {
        return {.subroutine = member->method, .owner = cls, .site = {}};
      }
    }
  }
  return {};
}

const ClassDecl* HandleClassOf(const std::vector<ModuleItem*>& items,
                               std::string_view name,
                               const CompilationUnit& unit) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl && item->name == name) {
      return FindClassDecl(item->data_type.type_name, &unit);
    }
  }
  return nullptr;
}

const std::vector<ModuleItem*>& ElementItems(const CompilationUnit& unit,
                                             std::string_view name) {
  static const std::vector<ModuleItem*> kNone;
  for (const std::vector<ModuleDecl*>* decls :
       {&unit.modules, &unit.interfaces}) {
    for (const ModuleDecl* element : *decls) {
      if (element->name == name) return element->items;
    }
  }
  return kNone;
}

const std::vector<ModuleItem*>& InstanceItems(const Expr& path,
                                              const ModuleDecl& decl,
                                              const CompilationUnit& unit) {
  const bool kWithin = path.kind == ExprKind::kMemberAccess;
  const std::vector<ModuleItem*>& outer =
      kWithin ? InstanceItems(*path.lhs, decl, unit) : decl.items;
  const std::string_view kName = kWithin ? path.rhs->text : path.text;
  const auto kInstance =
      std::ranges::find_if(outer, [kName](const ModuleItem* item) {
        return item->kind == ModuleItemKind::kModuleInst &&
               item->inst_name == kName;
      });
  return ElementItems(unit, kInstance == outer.end()
                                ? std::string_view()
                                : (*kInstance)->inst_module);
}

CallTarget NamedSubroutine(std::string_view name, const ModuleDecl& decl,
                           const CompilationUnit& unit) {
  const CallTarget kOwn = TargetAmong(decl.items, SiteKind::kModule, name);
  if (kOwn.subroutine != nullptr) return kOwn;
  const CallTarget kImported = ImportedSubroutine(decl.items, name, unit);
  if (kImported.subroutine != nullptr) return kImported;
  return TargetAmong(unit.cu_items, SiteKind::kUnit, name);
}

}  // namespace

CallTarget AttachedCall(const Expr& call, const ModuleInUnit& scope) {
  const ModuleDecl& decl = scope.decl;
  const CompilationUnit& unit = scope.unit;
  if (IsNameRef(call.lhs, call.callee)) {
    return NamedSubroutine(call.callee, decl, unit);
  }
  const Expr& access = *call.lhs;
  const std::string_view kScope = access.lhs->text;
  const std::string_view kName = access.rhs->text;
  if (!access.is_scope_resolution) {
    const CallTarget kMethod =
        MethodOf(HandleClassOf(decl.items, kScope, unit), kName, unit);
    if (kMethod.subroutine != nullptr) return kMethod;
    return TargetAmong(InstanceItems(*access.lhs, decl, unit),
                       SiteKind::kModule, kName);
  }
  const CallTarget kInPackage =
      TargetAmong(PackageItems(unit, kScope), SiteKind::kPackage, kName);
  if (kInPackage.subroutine != nullptr) return kInPackage;
  return MethodOf(FindClassDecl(kScope, &unit), kName, unit);
}

const ModuleItem* AttachedCallTarget(const Expr& call,
                                     const ModuleInUnit& scope) {
  return AttachedCall(call, scope).subroutine;
}

}  // namespace delta
