#include "elaborator/outer_subroutines.h"

#include <algorithm>
#include <string_view>
#include <vector>

#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/outer_scope_order.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/scope_value_type.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

const ModuleItem* SubroutineAmong(const std::vector<ModuleItem*>& items,
                                  std::string_view name) {
  const auto kFound = std::ranges::find_if(items, [&](const ModuleItem* item) {
    return item->name == name && IsSubroutine(*item);
  });
  return kFound == items.end() ? nullptr : *kFound;
}

const ModuleItem* SubroutineOfPackage(std::string_view package,
                                      std::string_view name,
                                      const OuterNames& names) {
  const PackageDecl* declaring = PackageNamed(
      names.unit,
      ProvidedNameOrigin(&names.unit, names.provided, package, name));
  return declaring == nullptr ? nullptr
                              : SubroutineAmong(declaring->items, name);
}

const ModuleItem* SubroutineVisibleAmong(const std::vector<ModuleItem*>& items,
                                         std::string_view name,
                                         const OuterNames& names) {
  if (const ModuleItem* own = SubroutineAmong(items, name)) return own;
  return SubroutineOfPackage(
      ImportedNameOrigin(&names.unit, names.provided, items, name), name,
      names);
}

bool NamesItsScope(const Expr& call) {
  return call.lhs->is_scope_resolution || !call.lhs->scope_prefix.empty();
}

const ModuleItem* SubroutineOfNamedScope(const Expr& call,
                                         const OuterNames& names) {
  return call.lhs->is_scope_resolution
             ? SubroutineOfPackage(call.lhs->lhs->text, call.lhs->rhs->text,
                                   names)
             : SubroutineAmong(names.unit.cu_items, call.callee);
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

const ModuleItem* OuterSubroutineCalledBy(const ModuleItem& caller,
                                          const Expr& call,
                                          const OuterNames& names) {
  if (NamesItsScope(call)) return SubroutineOfNamedScope(call, names);
  const PackageDecl* package = PackageHolding(names.unit, caller);
  return SubroutineVisibleAmong(
      package == nullptr ? names.unit.cu_items : package->items, call.callee,
      names);
}

const ModuleItem* OuterSubroutineCalledIn(const RtlirModule& mod,
                                          const GenBlockPrefixes& blocks,
                                          const Expr& call,
                                          const OuterNames& names) {
  if (NamesItsScope(call)) return SubroutineOfNamedScope(call, names);
  const NearestDeclaration kNearest =
      NearestDeclarationOf(call.callee, mod, blocks);
  if (kNearest.imported != nullptr)
    return SubroutineOfPackage(kNearest.imported->package, call.callee, names);
  for (const RtlirImport* place : PlacesOutside(call.callee, mod)) {
    const ModuleItem* found =
        place == nullptr
            ? SubroutineAmong(names.unit.cu_items, call.callee)
            : SubroutineOfPackage(place->package_name, call.callee, names);
    if (found != nullptr) return found;
  }
  return nullptr;
}

}  // namespace delta
