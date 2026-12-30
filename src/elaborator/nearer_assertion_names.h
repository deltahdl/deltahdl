#pragma once

#include <functional>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/elaborator_scope_rules_names.h"
#include "parser/ast_module.h"

namespace delta {

class PropertyRegistry;

using NamesOfPackage =
    std::function<const ProvidedNames&(std::string_view package)>;

void RecordNearerNames(const std::vector<ModuleItem*>& items,
                       const std::unordered_set<std::string_view>& others,
                       const NamesOfPackage& provided,
                       PropertyRegistry& registry);

}  // namespace delta
