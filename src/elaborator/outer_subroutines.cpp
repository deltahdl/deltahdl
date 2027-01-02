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

FoundName NameAmong(const std::vector<ModuleItem*>& items,
                    std::string_view name) {
  FoundName found;
  for (const ModuleItem* item : items) {
    if (item->name != name || !item->method_class.empty()) continue;
    found.is_declared = true;
    if (IsCallee(*item)) found.item = item;
  }
  return found;
}

const ModuleItem* CalleeOfPackage(std::string_view package,
                                  std::string_view name,
                                  const OuterNames& names) {
  const PackageDecl* declaring = PackageNamed(
      names.unit,
      ProvidedNameOrigin(&names.unit, names.provided, package, name));
  return declaring == nullptr ? nullptr
                              : NameAmong(declaring->items, name).item;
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
  if (PackageNamed(names.unit, name.scope_prefix) != nullptr)
    return CalleeOfPackage(name.scope_prefix, name.text, names);
  if (!name.scope_prefix.empty())
    return NameAmong(names.unit.cu_items, name.text).item;
  const PackageDecl* package =
      caller == nullptr ? nullptr : PackageHolding(names.unit, *caller);
  const std::vector<ModuleItem*>& items =
      package == nullptr ? names.unit.cu_items : package->items;
  const FoundName kOwn = NameAmong(items, name.text);
  return kOwn.is_declared ? kOwn.item : NameImportedBy(items, name, names).item;
}

}  // namespace delta
