#include "elaborator/unit_typedef_arrays.h"

#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/arena.h"
#include "elaborator/type_eval.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using ArrayTypedefs = std::unordered_map<std::string_view, const ModuleItem*>;

const ModuleItem* ArrayTypedefNamedBy(const DataType& type,
                                      const ArrayTypedefs& array_typedefs) {
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty())
    return nullptr;
  const auto kFound = array_typedefs.find(type.type_name);
  return kFound == array_typedefs.end() ? nullptr : kFound->second;
}

const ModuleItem* ArrayTypedefStoodForBy(const ModuleItem& renaming,
                                         const ArrayTypedefs& array_typedefs) {
  return renaming.unpacked_dims.empty()
             ? ArrayTypedefNamedBy(renaming.typedef_type, array_typedefs)
             : &renaming;
}

bool DeclaresOneOfItsType(const ModuleItem& item) {
  return (item.kind == ModuleItemKind::kVarDecl ||
          item.kind == ModuleItemKind::kParamDecl) &&
         item.unpacked_dims.empty();
}

void AdoptScopeTypedefArrays(const std::vector<ModuleItem*>& items,
                             const PackageDecl* pkg, Arena& arena) {
  ArrayTypedefs array_typedefs;
  for (ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kTypedef) {
      const ModuleItem* array = ArrayTypedefStoodForBy(*item, array_typedefs);
      if (array != nullptr) array_typedefs[item->name] = array;
      continue;
    }
    if (!DeclaresOneOfItsType(*item)) continue;
    const ModuleItem* td = ArrayTypedefNamedBy(item->data_type, array_typedefs);
    if (td == nullptr) continue;
    const bool kWasConst = item->data_type.is_const;
    item->data_type = pkg != nullptr ? PackageTypedefType(*td, *pkg, arena)
                                     : td->typedef_type;
    item->data_type.is_const = kWasConst;
    item->unpacked_dims = td->unpacked_dims;
  }
}

}  // namespace

void AdoptUnitTypedefArrays(CompilationUnit* unit, Arena& arena) {
  for (const PackageDecl* pkg : unit->packages)
    AdoptScopeTypedefArrays(pkg->items, pkg, arena);
  AdoptScopeTypedefArrays(unit->cu_items, nullptr, arena);
}

}  // namespace delta
