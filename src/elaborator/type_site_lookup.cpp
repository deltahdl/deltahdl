#include "elaborator/type_site_lookup.h"

#include <algorithm>
#include <cstddef>
#include <string_view>
#include <vector>

#include "elaborator/elaborator_class_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

constexpr std::string_view kUnitScope = "$unit";

std::string_view DeclaredName(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kClassDecl ? item.class_decl->name
                                                 : item.name;
}

FoundItem ItemBefore(const TypeSite& site, ModuleItemKind kind,
                     std::string_view name) {
  FoundItem found;
  for (std::size_t i = 0; i < site.end; ++i) {
    const ModuleItem& item = *(*site.items)[i];
    if (item.kind == kind && DeclaredName(item) == name &&
        item.forward_type_kind == DataTypeKind::kImplicit) {
      found = {.item = &item, .site = site};
      found.site.end = i;
    }
  }
  return found;
}

FoundItem PackageItem(const CompilationUnit& unit, std::string_view package,
                      ModuleItemKind kind, std::string_view name) {
  FoundItem found;
  for (const PackageDecl* decl : unit.packages) {
    if (decl->name == package) {
      found = ItemBefore({&decl->items, decl->items.size(), SiteKind::kPackage},
                         kind, name);
    }
  }
  return found;
}

FoundItem ImportedItem(const CompilationUnit& unit,
                       const std::vector<ModuleItem*>& items, std::size_t end,
                       ModuleItemKind kind, std::string_view name) {
  FoundItem found;
  for (std::size_t i = 0; i < end; ++i) {
    if (items[i]->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& import = items[i]->import_item;
    if (!import.is_wildcard && import.item_name != name) continue;
    const FoundItem kHit = PackageItem(unit, import.package_name, kind, name);
    if (kHit.item != nullptr) found = kHit;
  }
  return found;
}

bool ClassHidesTypedef(const CompilationUnit& unit, const TypeSite& site,
                       ModuleItemKind kind, std::string_view name) {
  if (kind != ModuleItemKind::kTypedef) return false;
  constexpr ModuleItemKind kClass = ModuleItemKind::kClassDecl;
  return ItemBefore(site, kClass, name).item != nullptr ||
         ImportedItem(unit, *site.items, site.end, kClass, name).item !=
             nullptr;
}

bool NamesTypedefAbove(const TypeSite& site, std::string_view name) {
  return std::any_of(
      site.items->begin(),
      site.items->begin() + static_cast<std::ptrdiff_t>(site.end),
      [name](const ModuleItem* item) {
        return item->kind == ModuleItemKind::kTypedef && item->name == name;
      });
}

bool ParameterHides(const TypeSite& site, ModuleItemKind kind,
                    std::string_view name) {
  if (kind != ModuleItemKind::kTypedef && kind != ModuleItemKind::kNettypeDecl)
    return false;
  if (site.type_parameters != nullptr && site.type_parameters->contains(name))
    return true;
  return ItemBefore(site, ModuleItemKind::kParamDecl, name).item != nullptr;
}

TypeSite SearchedFor(TypeSite site, ModuleItemKind kind,
                     std::string_view name) {
  const bool kToTheEnd =
      kind == ModuleItemKind::kFunctionDecl ||
      kind == ModuleItemKind::kClassDecl ||
      (kind == ModuleItemKind::kTypedef && NamesTypedefAbove(site, name));
  if (kToTheEnd) site.end = site.items->size();
  return site;
}

FoundItem SiteItem(const CompilationUnit& unit, const TypeSite& site,
                   ModuleItemKind kind, std::string_view name) {
  FoundItem found = ItemBefore(SearchedFor(site, kind, name), kind, name);
  if (found.item == nullptr) {
    found = ImportedItem(unit, *site.items, site.end, kind, name);
  }
  if (found.item == nullptr && (ClassHidesTypedef(unit, site, kind, name) ||
                                ParameterHides(site, kind, name))) {
    return found;
  }
  if (found.item == nullptr && site.outer != nullptr) {
    return SiteItem(unit, *site.outer, kind, name);
  }
  if (found.item == nullptr && site.kind == SiteKind::kModule) {
    found = SiteItem(unit, UnitSite(unit), kind, name);
  }
  return found;
}

bool Declares(const ModuleItem& item, const ClassDecl& cls) {
  return item.kind == ModuleItemKind::kClassDecl && item.class_decl == &cls;
}

bool HoldsNested(const ClassDecl& outer, const ClassDecl& cls) {
  return std::ranges::any_of(outer.members, [&cls](const ClassMember* member) {
    const ClassDecl* nested = member->nested_class;
    return nested != nullptr && (nested == &cls || HoldsNested(*nested, cls));
  });
}

bool Holds(const ModuleItem& item, const ClassDecl& cls);

bool HoldAny(const std::vector<ModuleItem*>& items, const ClassDecl& cls) {
  return std::ranges::any_of(
      items, [&cls](const ModuleItem* item) { return Holds(*item, cls); });
}

bool Holds(const ModuleItem& item, const ClassDecl& cls) {
  if (item.kind == ModuleItemKind::kClassDecl)
    return item.class_decl == &cls || HoldsNested(*item.class_decl, cls);
  return HoldAny(item.gen_body, cls) ||
         (item.gen_else != nullptr && Holds(*item.gen_else, cls)) ||
         std::ranges::any_of(item.gen_case_items,
                             [&cls](const GenerateCaseItem& branch) {
                               return HoldAny(branch.body, cls);
                             });
}

template <typename Claims>
TypeSite SiteClaiming(const ClassDecl& cls, const CompilationUnit& unit,
                      Claims claims) {
  auto among = [&](const std::vector<ModuleItem*>& items) {
    return std::ranges::any_of(
        items, [&](const ModuleItem* item) { return claims(*item, cls); });
  };
  for (const auto* group :
       {&unit.modules, &unit.interfaces, &unit.programs, &unit.checkers}) {
    for (const ModuleDecl* decl : *group) {
      if (among(decl->items))
        return {.items = &decl->items,
                .end = decl->items.size(),
                .kind = SiteKind::kModule,
                .outer = nullptr,
                .actuals = nullptr,
                .type_parameters = &decl->type_param_names};
    }
  }
  for (const PackageDecl* pkg : unit.packages) {
    if (among(pkg->items))
      return {&pkg->items, pkg->items.size(), SiteKind::kPackage};
  }
  return UnitSite(unit);
}

}  // namespace

TypeSite UnitSite(const CompilationUnit& unit) {
  return {&unit.cu_items, unit.cu_items.size(), SiteKind::kUnit};
}

const CompilationUnit& UnitDeclaring(const ClassDecl& cls,
                                     const CompilationUnit& among) {
  auto declared = among.declaring_units->find(&cls);
  return declared == among.declaring_units->end() ? among : *declared->second;
}

TypeSite DeclaringSite(const ClassDecl& cls, const CompilationUnit& unit) {
  if (std::ranges::contains(unit.classes, &cls)) return UnitSite(unit);
  const TypeSite kOwn = SiteClaiming(cls, unit, Declares);
  return kOwn.kind == SiteKind::kUnit ? SiteClaiming(cls, unit, Holds) : kOwn;
}

const ClassDecl* ClassIn(const CompilationUnit& unit, const TypeSite& site,
                         std::string_view name) {
  const TypeSite kWhole{site.items, site.items->size(), site.kind, site.outer};
  const FoundItem kFound =
      SiteItem(unit, kWhole, ModuleItemKind::kClassDecl, name);
  if (kFound.item != nullptr) return kFound.item->class_decl;
  if (site.kind == SiteKind::kPackage) return nullptr;
  for (const ClassDecl* decl : unit.classes) {
    if (decl->name == name) return decl;
  }
  return nullptr;
}

const ClassDecl* ScopedClass(const CompilationUnit& unit, const TypeSite& site,
                             std::string_view scope_name,
                             std::string_view name) {
  if (scope_name == kUnitScope) return ClassIn(unit, UnitSite(unit), name);
  const FoundItem kInPackage =
      PackageItem(unit, scope_name, ModuleItemKind::kClassDecl, name);
  if (kInPackage.item != nullptr) return kInPackage.item->class_decl;
  return NestedClassInHierarchy(ClassIn(unit, site, scope_name), name, &unit);
}

const ClassDecl* BaseClassIn(const CompilationUnit& among,
                             const ClassDecl& cls) {
  const CompilationUnit& unit = UnitDeclaring(cls, among);
  const TypeSite kSite = DeclaringSite(cls, unit);
  const ClassDecl* scoped =
      cls.base_class_scope.empty()
          ? nullptr
          : ScopedClass(unit, kSite, cls.base_class_scope, cls.base_class);
  return scoped != nullptr ? scoped : ClassIn(unit, kSite, cls.base_class);
}

FoundItem NamedItemOf(const CompilationUnit& unit, const TypeSite& site,
                      const DataType& type, ModuleItemKind kind) {
  if (type.scope_name == kUnitScope) {
    return SiteItem(unit, UnitSite(unit), kind, type.type_name);
  }
  if (!type.scope_name.empty()) {
    return PackageItem(unit, type.scope_name, kind, type.type_name);
  }
  return SiteItem(unit, site, kind, type.type_name);
}

FoundItem TypedefOf(const CompilationUnit& unit, const TypeSite& site,
                    const DataType& type) {
  return NamedItemOf(unit, site, type, ModuleItemKind::kTypedef);
}

}  // namespace delta
