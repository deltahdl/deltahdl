#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace delta {

struct ClassDecl;
struct CovergroupDecl;
struct EventExpr;
struct Expr;
struct ModuleItem;
struct Stmt;

using GenBlockConsts = std::vector<std::pair<std::string_view, int64_t>>;

using GenBlockPrefixes = std::vector<std::string_view>;

inline bool IsDeclarationStep(std::string_view step) {
  return step.ends_with(':');
}

template <typename Steps>
std::string_view BlockAtDepth(const Steps& steps, std::size_t depth) {
  std::string_view block;
  for (const auto& step : steps) {
    if (depth == 0) break;
    if (IsDeclarationStep(step)) continue;
    block = step;
    --depth;
  }
  return block;
}

inline std::string_view InnermostScope(const GenBlockPrefixes& scopes) {
  return scopes.empty() ? std::string_view{} : scopes.back();
}

inline bool ParamVisibleFromScopes(std::string_view decl_prefix,
                                   const GenBlockPrefixes& scopes) {
  if (decl_prefix.empty()) return true;
  for (std::string_view scope : scopes) {
    if (scope == decl_prefix) return true;
  }
  return false;
}

inline std::optional<std::size_t> ScopeDepth(std::string_view decl_prefix,
                                             const GenBlockPrefixes& scopes) {
  if (decl_prefix.empty()) return 0;
  const auto kScope = std::ranges::find(scopes, decl_prefix);
  if (kScope == scopes.end()) return std::nullopt;
  return static_cast<std::size_t>(kScope - scopes.begin()) + 1;
}

inline std::string_view DeclaredScopedName(
    std::string_view name, const GenBlockPrefixes& scopes,
    const std::unordered_set<std::string_view>& declared) {
  for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
    auto found = declared.find(std::string(*it) + std::string(name));
    if (found != declared.end()) return *found;
  }
  return name;
}

struct ScopedDeclarations {
  const GenBlockPrefixes& scopes;
  const std::unordered_set<std::string_view>& declared;
};

struct RtlirLoopIndex {
  std::string_view name;
  int64_t value = 0;
};

using LoopIndicesByBlock = std::unordered_map<std::string_view, RtlirLoopIndex>;

struct RtlirBlockType {
  std::string_view gen_block_prefix;
  std::string_view name;
};

struct RtlirImportedName {
  std::string_view gen_block_prefix;
  std::string_view name;
  std::string_view package;
  std::optional<int64_t> value;
  std::optional<int64_t> two_state_reading;
};

struct HierStep {
  std::string_view name;
  bool has_index = false;
  int64_t index = 0;
  std::string_view external_name;
  std::string_view genvar;
};

using HierPath = std::vector<HierStep>;

struct RtlirGenBlockCovergroup {
  const CovergroupDecl* decl = nullptr;
  std::string_view gen_block_prefix;
  GenBlockConsts gen_block_consts;
};

struct RtlirGenBlockSubroutine {
  ModuleItem* decl = nullptr;
  HierPath gen_block_path;
  GenBlockConsts gen_block_consts;
  GenBlockPrefixes gen_block_prefixes;
};

struct RtlirGenBlockMember {
  enum class Kind : uint8_t { kStorage, kParam, kIndex };
  Kind kind = Kind::kStorage;
  std::string_view name;
  std::string_view storage;
  size_t param_index = 0;
  int64_t index_value = 0;
  HierPath gen_block_path;
};

struct RtlirGenBlockTypedef {
  ModuleItem* item = nullptr;
  HierPath gen_block_path;
};

struct RtlirGenBlockImport {
  const ModuleItem* item = nullptr;
  HierPath gen_block_path;
};

struct RtlirGenBlockClass {
  const ClassDecl* decl = nullptr;
  HierPath gen_block_path;
  GenBlockPrefixes gen_block_prefixes;
};

struct RtlirGenBlockLet {
  const ModuleItem* item = nullptr;
  HierPath gen_block_path;
  GenBlockPrefixes gen_block_prefixes;
};

struct RtlirGenBlockClocking {
  size_t index = 0;
  const ModuleItem* block = nullptr;
  HierPath gen_block_path;
  GenBlockPrefixes gen_block_prefixes;
  GenBlockConsts gen_block_consts;
};

struct RtlirAssertionItemDecl {
  const ModuleItem* item = nullptr;
  HierPath gen_block_path;
  GenBlockPrefixes gen_block_prefixes;
  const ModuleItem* clocking_block = nullptr;
};

struct RtlirAssertion {
  const ModuleItem* item = nullptr;
  HierPath gen_block_path;
  GenBlockPrefixes gen_block_prefixes;
  const std::vector<EventExpr>* leading_clock = nullptr;
};

inline void RecordGenBlockMember(std::vector<RtlirGenBlockMember>& members,
                                 const HierPath& path,
                                 RtlirGenBlockMember member) {
  if (path.empty()) return;
  for (const HierStep& step : path) {
    if (step.name.empty()) return;
  }
  member.gen_block_path = path;
  members.push_back(std::move(member));
}

struct InstArrayDim {
  int64_t left = 0;
  int64_t right = 0;

  [[nodiscard]] int64_t Size() const {
    return (left < right ? right - left : left - right) + 1;
  }
  [[nodiscard]] int64_t IndexFromLeft(int64_t from_left) const {
    return left <= right ? left + from_left : left - from_left;
  }
  [[nodiscard]] int64_t FromLeft(int64_t index) const {
    return left <= right ? index - left : left - index;
  }
};

struct InstArrayElement {
  std::string_view name;
  std::string_view path;
  int64_t left = 0;
  int64_t right = 0;
  int64_t index = 0;
  std::vector<InstArrayDim> dims;
  std::vector<int64_t> indices;
  std::vector<const Expr*> connections;
};

struct RtlirImport {
  std::string_view package_name;
  std::string_view item_name;
  bool is_wildcard = false;
  std::string_view scope_prefix;
  bool from_unit = false;
};

struct RtlirBlockParamOverride {
  const Stmt* decl = nullptr;
  Expr* init = nullptr;
};

}  // namespace delta
