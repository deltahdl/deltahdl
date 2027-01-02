#include "elaborator/outer_subroutines.h"

#include <algorithm>
#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/scope_value_type.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

const ModuleItem* CalleeAmong(const std::vector<ModuleItem*>& items,
                              std::string_view name) {
  const auto kFound = std::ranges::find_if(items, [&](const ModuleItem* item) {
    return item->name == name && IsCallee(*item);
  });
  return kFound == items.end() ? nullptr : *kFound;
}

const ModuleItem* CalleeOfPackage(std::string_view package,
                                  std::string_view name,
                                  const OuterNames& names) {
  const PackageDecl* declaring = PackageNamed(
      names.unit,
      ProvidedNameOrigin(&names.unit, names.provided, package, name));
  return declaring == nullptr ? nullptr : CalleeAmong(declaring->items, name);
}

std::vector<ModuleItem*> ImportsInReach(const std::vector<ModuleItem*>& items,
                                        SourceLoc reference) {
  std::vector<ModuleItem*> in_reach;
  for (ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kImportDecl &&
        (!item->import_item.is_wildcard ||
         PrecedesInText(item->loc, reference)))
      in_reach.push_back(item);
  }
  return in_reach;
}

}  // namespace

const PackageDecl* PackageHolding(const CompilationUnit& unit,
                                  const ModuleItem& item) {
  const auto kFound =
      std::ranges::find_if(unit.packages, [&](const PackageDecl* package) {
        return std::ranges::contains(package->items, &item);
      });
  return kFound == unit.packages.end() ? nullptr : *kFound;
}

FoundName NameImportedBy(const std::vector<ModuleItem*>& items,
                         const Expr& name, const OuterNames& names) {
  const std::string_view kOrigin =
      ImportedNameOrigin(&names.unit, names.provided,
                         ImportsInReach(items, name.range.start), name.text);
  if (kOrigin.empty()) return {};
  return {.is_declared = true,
          .item = CalleeOfPackage(kOrigin, name.text, names)};
}

const ModuleItem* CalleeOutside(const Expr& name, const ModuleItem* caller,
                                const OuterNames& names) {
  if (name.is_scope_resolution)
    return CalleeOfPackage(name.lhs->text, name.rhs->text, names);
  if (!name.scope_prefix.empty())
    return CalleeAmong(names.unit.cu_items, name.text);
  const PackageDecl* package =
      caller == nullptr ? nullptr : PackageHolding(names.unit, *caller);
  const std::vector<ModuleItem*>& items =
      package == nullptr ? names.unit.cu_items : package->items;
  if (const ModuleItem* own = CalleeAmong(items, name.text)) return own;
  return NameImportedBy(items, name, names).item;
}

}  // namespace delta
