#include "elaborator/argument_place.h"

#include <cstddef>
#include <ranges>
#include <string_view>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_design.h"

namespace delta {

namespace {

ConstantsOfUnit UnitOf(const RtlirModule* instance,
                       const ConstantsOfDesign& design) {
  if (design.units.size() == 1) return design.units.front();
  return instance == nullptr
             ? ConstantsOfUnit{}
             : design.units.at(static_cast<std::size_t>(instance->unit_index));
}

void HideModulesFrom(const NameScope* module, const NameScope& unit,
                     ScopeMap& constants) {
  for (; module != nullptr && module != &unit; module = module->outer) {
    for (const auto& [kName, kSymbol] : module->names) constants.erase(kName);
  }
}

void EnterScopesWithin(const std::vector<const NameScope*>& within,
                       ArgumentSurroundings& around) {
  for (const NameScope* scope : std::views::reverse(within)) {
    if (around.instance != nullptr && around.locals.empty() &&
        scope->is_generate_block) {
      around.blocks = around.instance->instantiated_gen_bodies.at(scope->items);
      continue;
    }
    for (const auto& [kName, kSymbol] : scope->names)
      around.locals.insert(kName);
  }
}

void TakeDeclarationsOf(const NameScope& scope, ArgumentSurroundings& around) {
  for (const auto& [kName, kSymbol] : scope.names) {
    if (kSymbol.kind == SymbolKind::kFunction)
      around.functions.insert_or_assign(kName, kSymbol.function);
    if (kSymbol.kind == SymbolKind::kClass)
      around.classes.insert_or_assign(kName, kSymbol.cls);
  }
}

}  // namespace

ArgumentPlace::ArgumentPlace(const ArgumentSurroundings& around)
    : instance_(around.instance),
      blocks_(around.blocks),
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
  if (module != nullptr && instance != nullptr &&
      module->module == instance->decl) {
    around.instance = instance;
  }
  const ConstantsOfUnit kUnit = UnitOf(around.instance, design);
  around.unit = kUnit.unit;
  around.functions = design.package_functions;
  if (kUnit.unit != nullptr) {
    around.constants = *kUnit.constants;
    around.classes = ClassesByName(kUnit.unit->classes);
  }
  HideModulesFrom(module, scopes.Unit(), around.constants);
  EnterScopesWithin(within, around);
  if (around.instance != nullptr) {
    BindModuleConstants(*around.instance, around.blocks, around.constants);
    for (const WildcardImport& import : module->wildcards)
      TakeDeclarationsOf(*import.from, around);
    TakeDeclarationsOf(*module, around);
  }
  for (const std::string_view kName : around.locals)
    around.constants.erase(kName);
  return around;
}

}  // namespace delta
