#pragma once

#include <cstdint>
#include <set>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>

#include "common/source_loc.h"
#include "elaborator/class_ancestry.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/uwire_drivers.h"
#include "elaborator/var_array_info.h"
#include "parser/ast_type.h"

namespace delta {

using AliasBitRef = std::pair<std::string_view, uint32_t>;

struct ModuleScopeNames {
  std::unordered_set<std::string_view> declared;
  std::unordered_set<std::string_view> nets;
  std::unordered_map<std::string_view, SourceLoc> cont_targets;
  std::unordered_map<std::string_view, SourceLoc> proc_targets;
  std::unordered_set<std::string_view> initialized;
  UwireDrivers uwire_drivers;
  std::unordered_set<std::string_view> interconnects;
  std::unordered_map<std::string_view, SourceLoc> force_targets;
  std::unordered_map<std::string_view, DataTypeKind> var_types;
  std::unordered_map<std::string_view, std::string_view> class_var_types;
  HandleArgs class_var_args;
  std::unordered_set<std::string_view> scalar_vars;
  std::unordered_set<std::string_view> real_params;
  std::unordered_map<std::string_view, VarSelectShape> select_shapes;
  std::unordered_set<std::string_view> class_vars;
  std::unordered_set<std::string_view> declared_interconnects;
  std::set<std::pair<AliasBitRef, AliasBitRef>> alias_bit_pairs;
  std::unordered_map<std::string_view, VarArrayInfo> var_arrays;
  std::unordered_map<std::string_view, VarArrayInfo> net_arrays;
  std::unordered_map<std::string_view, SourceLoc> output_targets;
};

}  // namespace delta
