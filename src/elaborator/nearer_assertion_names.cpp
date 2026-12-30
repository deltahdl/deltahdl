#include "elaborator/nearer_assertion_names.h"

#include <format>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/property_rewrite.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

bool IsVisibleOnlyBelow(ModuleItemKind kind) {
  switch (kind) {
    case ModuleItemKind::kVarDecl:
    case ModuleItemKind::kNetDecl:
    case ModuleItemKind::kParamDecl:
    case ModuleItemKind::kTypedef:
      return true;
    default:
      return false;
  }
}

void RecordImport(const ModuleItem& item, const NamesOfPackage& provided,
                  PropertyRegistry& registry) {
  const ImportItem& imported = item.import_item;
  for (const auto& [kName, kPackage] : provided(imported.package_name)) {
    if (!imported.is_wildcard && imported.item_name != kName) continue;
    registry.RecordNearer(
        {.name = kName,
         .decl = registry.Find(std::format("{}::{}", kPackage, kName)),
         .visible_from = item.loc});
  }
}

void RecordImports(const std::vector<ModuleItem*>& items, bool by_wildcard,
                   const NamesOfPackage& provided, PropertyRegistry& registry) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kImportDecl &&
        item->import_item.is_wildcard == by_wildcard) {
      RecordImport(*item, provided, registry);
    }
  }
}

void RecordDeclaration(ModuleItem* item, PropertyRegistry& registry) {
  if (!item->method_class.empty()) return;
  const bool kIsInstantiable = item->kind == ModuleItemKind::kSequenceDecl ||
                               item->kind == ModuleItemKind::kPropertyDecl;
  for (std::string_view name : NamesDeclaredIn({item})) {
    registry.RecordNearer({.name = name,
                           .decl = kIsInstantiable ? item : nullptr,
                           .visible_from = IsVisibleOnlyBelow(item->kind)
                                               ? item->loc
                                               : SourceLoc::None()});
  }
}

}  // namespace

void RecordNearerNames(const std::vector<ModuleItem*>& items,
                       const std::unordered_set<std::string_view>& others,
                       const NamesOfPackage& provided,
                       PropertyRegistry& registry) {
  if (registry.IsEmpty()) return;
  RecordImports(items, true, provided, registry);
  RecordImports(items, false, provided, registry);
  for (std::string_view name : others) {
    registry.RecordNearer(
        {.name = name, .decl = nullptr, .visible_from = SourceLoc::None()});
  }
  for (ModuleItem* item : items) RecordDeclaration(item, registry);
}

}  // namespace delta
