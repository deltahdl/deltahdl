#include "elaborator/outer_scope_order.h"

#include <algorithm>
#include <functional>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/unit_param_values.h"

namespace delta {

static int NearnessOf(const RtlirImport* place) {
  constexpr int kUnitItems = 1;
  if (place == nullptr) return kUnitItems;
  const int kByName = place->is_wildcard ? 0 : 1;
  return place->from_unit ? kByName : kUnitItems + 1 + kByName;
}

std::vector<const RtlirImport*> PlacesOutside(std::string_view name,
                                              const RtlirModule& mod) {
  std::vector<const RtlirImport*> places{nullptr};
  for (const RtlirImport& imp : mod.imports) {
    if (imp.scope_prefix.empty() && (imp.is_wildcard || imp.item_name == name))
      places.push_back(&imp);
  }
  std::ranges::stable_sort(places, std::greater<>{}, NearnessOf);
  return places;
}

const UnitParamValue* ConstantImportedAs(const RtlirImportedName& imported) {
  return FindUnitParamValueImported({.package_name = imported.package,
                                     .item_name = imported.name,
                                     .is_wildcard = false},
                                    imported.name);
}

const UnitParamValue* ConstantDeclaredOutside(std::string_view name,
                                              const RtlirModule& mod) {
  for (const RtlirImport* place : PlacesOutside(name, mod)) {
    const UnitParamValue* found =
        place == nullptr
            ? FindUnitParamValue(name)
            : FindUnitParamValueImported({.package_name = place->package_name,
                                          .item_name = place->item_name,
                                          .is_wildcard = place->is_wildcard},
                                         name);
    if (found != nullptr) return found;
  }
  return nullptr;
}

}  // namespace delta
