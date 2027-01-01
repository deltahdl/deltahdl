#include "elaborator/argument_place.h"

#include <algorithm>
#include <cstddef>
#include <ranges>
#include <string_view>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

const NameScope kNowhere;

ConstantsOfUnit UnitOf(const std::vector<const NameScope*>& within,
                       const ConstantsOfDesign& design) {
  const NameScope& outermost = within.empty() ? kNowhere : *within.back();
  const ClassDecl* const kClass =
      outermost.cls == nullptr ? outermost.header_of : outermost.cls;
  const auto kHolding =
      std::ranges::find_if(design.units, [&](const ConstantsOfUnit& each) {
        return std::ranges::contains(each.unit->classes, kClass) ||
               std::ranges::contains(each.unit->packages, outermost.package,
                                     &PackageDecl::name);
      });
  return kHolding == design.units.end() ? design.units.front() : *kHolding;
}

ConstantsOfUnit UnitOfModule(const NameScope* module,
                             const RtlirModule* instance, const NameScope& unit,
                             const ConstantsOfDesign& design) {
  if (design.units.size() == 1) return design.units.front();
  if (instance != nullptr)
    return design.units.at(static_cast<std::size_t>(instance->unit_index));
  while (module->outer != &unit) module = module->outer;
  return *std::ranges::find_if(design.units, [&](const ConstantsOfUnit& each) {
    return std::ranges::contains(each.unit->interfaces, module->module) ||
           std::ranges::contains(each.unit->modules, module->module);
  });
}

void TakeDeclarationsOf(const NameScope& scope, ArgumentSurroundings& around) {
  for (const auto& [kName, kSymbol] : scope.names) {
    if (kSymbol.kind == SymbolKind::kFunction)
      around.functions.insert_or_assign(kName, kSymbol.function);
    if (kSymbol.kind == SymbolKind::kClass)
      around.classes.insert_or_assign(kName, kSymbol.cls);
  }
}

void TakeVisibleFrom(const NameScope& scope, ArgumentSurroundings& around) {
  for (const WildcardImport& import : scope.wildcards)
    TakeDeclarationsOf(*import.from, around);
  TakeDeclarationsOf(scope, around);
}

void EnterPackage(const NameScope& scope, ArgumentSurroundings& around) {
  around.package = scope.package;
  TakeVisibleFrom(scope, around);
  for (const auto& [kName, kSymbol] : scope.names)
    around.constants.erase(kName);
  around.constants = PackageConstants(
      around.constants, **std::ranges::find(around.unit->packages,
                                            scope.package, &PackageDecl::name));
}

void TakeUnit(const ConstantsOfUnit& unit, ArgumentSurroundings& around) {
  around.unit = unit.unit;
  around.constants = *unit.constants;
  around.classes = ClassesByName(unit.unit->classes);
}

void HideModulesFrom(const NameScope* module, const NameScope& unit,
                     ScopeMap& constants) {
  for (; module != &unit; module = module->outer) {
    for (const auto& [kName, kSymbol] : module->names) constants.erase(kName);
  }
}

void BindImports(const ModuleDecl& module, ScopeMap& constants) {
  const ScopeMap kOfTheUnit = constants;
  for (const ModuleItem* item : module.items)
    BindImportConstants(module.items, item, kOfTheUnit, constants);
}

void EnterScopesWithin(const std::vector<const NameScope*>& within,
                       ArgumentSurroundings& around) {
  for (const NameScope* scope : std::views::reverse(within)) {
    if (around.instance != nullptr && around.locals.empty() &&
        scope->is_generate_block) {
      around.blocks = around.instance->instantiated_gen_bodies.at(scope->items);
    } else if (!scope->package.empty()) {
      EnterPackage(*scope, around);
    } else {
      for (const auto& [kName, kSymbol] : scope->names)
        around.locals.insert(kName);
    }
  }
}

}  // namespace

ArgumentPlace::ArgumentPlace(const ArgumentSurroundings& around)
    : instance_(around.instance),
      blocks_(around.blocks),
      package_(around.package),
      unit_(around.unit),
      functions_(&around.functions),
      classes_(&around.classes),
      locals_(around.locals) {}

ArgumentSurroundings SurroundingsOf(const NameScope& place,
                                    const RtlirModule* instance,
                                    const ValueScopes& scopes,
                                    const ConstantsOfDesign& design) {
  std::vector<const NameScope*> within;
  const NameScope* module = &place;
  for (; module != nullptr && module->module == nullptr;
       module = module->outer) {
    if (module != &scopes.Unit()) within.push_back(module);
  }
  ArgumentSurroundings around;
  around.functions = design.package_functions;
  if (module == nullptr) {
    TakeUnit(UnitOf(within, design), around);
  } else {
    if (instance != nullptr && module->module == instance->decl)
      around.instance = instance;
    TakeUnit(UnitOfModule(module, around.instance, scopes.Unit(), design),
             around);
    HideModulesFrom(module, scopes.Unit(), around.constants);
  }
  EnterScopesWithin(within, around);
  if (around.instance != nullptr) {
    BindModuleConstants(*around.instance, around.blocks, around.constants);
  } else if (module != nullptr) {
    BindImports(*module->module, around.constants);
  }
  if (module != nullptr) TakeVisibleFrom(*module, around);
  for (const std::string_view kName : around.locals)
    around.constants.erase(kName);
  return around;
}

}  // namespace delta
