#pragma once

#include <string_view>
#include <unordered_map>
#include <unordered_set>

namespace delta {

struct ScopeTypeNames {
  std::unordered_set<std::string_view> types;
  std::unordered_set<std::string_view> nettypes;
  std::unordered_set<std::string_view> udps;
};

struct CompilationUnitScopeNames {
  ScopeTypeNames own;
  std::unordered_map<std::string_view, ScopeTypeNames> packages;
  std::unordered_map<std::string_view, ScopeTypeNames> classes;
};

}  // namespace delta
