#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/net_data_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_key_match.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

void CheckPatternCoverage(const std::vector<StructMember>& members,
                          const std::unordered_set<std::string_view>& seen,
                          const std::vector<std::string_view>& type_keys,
                          const StructPatternTarget& target) {
  for (const auto& m : members) {
    if (seen.count(m.name) != 0) continue;
    if (TypeKeysCoverMember(type_keys, m,
                            {target.types, target.constants.of_type}))
      continue;
    target.diag.Error(
        target.loc,
        std::format("member '{}' not covered by assignment pattern", m.name),
        Subclause("10.9.2"));
    return;
  }
}

void CheckArrayItem(const Expr* item, const UnpackedArrayType& type,
                    const StructPatternTarget& target) {
  static const std::unordered_map<std::string_view, DataTypeKind> kNoVariables;
  ArrayPatternCheck{target.types, kNoVariables, target.constants, target.diag}
      .Check(item, type.element, type.dims, target.loc);
}

void CheckMemberItem(const Expr* item, const StructMember& member,
                     const StructPatternTarget& target) {
  const DataType kType = MemberWrittenType(member);
  if (member.unpacked_dims.empty()) {
    CheckStructPatternFor(item, &kType, target);
    return;
  }
  CheckArrayItem(item, {kType, member.unpacked_dims}, target);
}

void CheckArrayKeyValues(const Expr* pattern,
                         const std::vector<StructMember>& members,
                         const std::unordered_set<std::string_view>& seen,
                         const StructPatternTarget& target) {
  const TypeKeyScope kScope{target.types, target.constants.of_type};
  for (size_t i = 0; i < pattern->pattern_keys.size(); ++i) {
    const std::string kKey = TypeKeyName(pattern->pattern_keys[i]);
    const UnpackedArrayType kArray = ArrayTypeOfKey(kKey, target.types);
    if (kArray.dims.empty()) continue;
    const bool kSetsAMember =
        std::ranges::any_of(members, [&](const StructMember& m) {
          return !seen.contains(m.name) &&
                 TypeKeyReachesMember(kKey, m, kScope);
        });
    if (kSetsAMember) CheckArrayItem(pattern->elements[i], kArray, target);
  }
}

void CheckPatternKeys(const Expr* pattern,
                      const std::vector<StructMember>& members,
                      const StructPatternTarget& target) {
  std::unordered_map<std::string_view, const StructMember*> by_name;
  for (const auto& m : members) by_name.emplace(m.name, &m);
  std::unordered_set<std::string_view> seen;
  std::vector<std::string> names;
  names.reserve(pattern->pattern_keys.size());
  for (const Expr* key : pattern->pattern_keys)
    names.push_back(TypeKeyName(key));
  std::vector<std::string_view> type_keys;
  bool has_default = false;
  for (size_t i = 0; i < pattern->pattern_keys.size(); ++i) {
    auto key = pattern->pattern_keys[i]->text;
    if (key == "default") {
      has_default = true;
      continue;
    }
    if (IsTypeKey(names[i], target.types.typedefs)) {
      type_keys.push_back(names[i]);
      CheckStructKeyValue(pattern->elements[i], names[i], target);
      continue;
    }
    auto member = by_name.find(key);
    if (member == by_name.end()) {
      target.diag.Error(target.loc,
                        std::format("'{}' is not a member of the struct", key),
                        Subclause("10.9.2"));
    } else {
      CheckMemberItem(pattern->elements[i], *member->second, target);
    }
    if (!seen.insert(key).second) {
      target.diag.Error(
          target.loc, std::format("duplicate member key '{}' in pattern", key),
          Subclause("10.9.2"));
    }
  }
  CheckArrayKeyValues(pattern, members, seen, target);
  if (!has_default) CheckPatternCoverage(members, seen, type_keys, target);
}

bool HasPackedDims(const DataType& type) {
  return type.packed_dim_left != nullptr;
}

const DataType* MemberOwnerOf(const DataType& type,
                              const TypedefMap& typedefs) {
  std::vector<std::string_view> names;
  const DataType* t = FollowTypedefs(type, typedefs, names);
  if (t == nullptr || t->struct_members.empty() || HasPackedDims(type))
    return nullptr;
  const bool kPackedArray =
      std::ranges::any_of(names, [&typedefs](std::string_view name) {
        return HasPackedDims(typedefs.at(name));
      });
  return kPackedArray ? nullptr : t;
}

}  // namespace

const std::vector<StructMember>* StructMembersOf(const DataType& type,
                                                 const TypedefMap& typedefs) {
  const DataType* owner = MemberOwnerOf(type, typedefs);
  return owner != nullptr ? &owner->struct_members : nullptr;
}

void CheckStructPattern(const Expr* pattern,
                        const std::vector<StructMember>& members,
                        const StructPatternTarget& target) {
  if (!pattern->pattern_keys.empty()) {
    CheckPatternKeys(pattern, members, target);
    return;
  }
  if (PatternReplication(pattern) != nullptr) {
    auto count = PositionalItemCount(pattern, target.constants.of_value);
    if (count && *count != static_cast<int64_t>(members.size())) {
      target.diag.Error(target.loc,
                        std::format("replication supplies {} values, but "
                                    "struct has {} members",
                                    *count, members.size()),
                        Subclause("5.10"));
    }
    return;
  }
  if (pattern->elements.size() != members.size()) {
    target.diag.Error(target.loc,
                      std::format("positional struct pattern has {} elements, "
                                  "but struct has {} members",
                                  pattern->elements.size(), members.size()),
                      Subclause("10.9.2"));
    return;
  }
  for (size_t i = 0; i < members.size(); ++i)
    CheckMemberItem(pattern->elements[i], members[i], target);
}

namespace {

const DataType* OwnerOfPattern(const Expr* value, const DataType* target_type,
                               const StructPatternTarget& target,
                               const Expr*& pattern) {
  pattern = value;
  const DataType* owner = nullptr;
  if (value->kind == ExprKind::kCast &&
      value->lhs->kind == ExprKind::kAssignmentPattern) {
    pattern = value->lhs;
    auto it = target.types.typedefs.find(value->text);
    if (it != target.types.typedefs.end())
      owner = MemberOwnerOf(it->second, target.types.typedefs);
  } else if (value->kind == ExprKind::kAssignmentPattern &&
             target_type != nullptr) {
    owner = MemberOwnerOf(*target_type, target.types.typedefs);
  }
  return owner;
}

}  // namespace

void CheckStructPatternFor(const Expr* value, const DataType* target_type,
                           const StructPatternTarget& target) {
  const Expr* pattern = nullptr;
  const DataType* owner = OwnerOfPattern(value, target_type, target, pattern);
  if (owner != nullptr && owner->kind != DataTypeKind::kUnion)
    CheckStructPattern(pattern, owner->struct_members, target);
}

bool CheckStructKeyValue(const Expr* value, std::string_view key,
                         const StructPatternTarget& target) {
  auto it = target.types.typedefs.find(key);
  if (it == target.types.typedefs.end() ||
      target.types.typedef_dims.contains(key) ||
      MemberOwnerOf(it->second, target.types.typedefs) == nullptr)
    return false;
  CheckStructPatternFor(value, &it->second, target);
  return true;
}

void CheckStructOrUnionPatternFor(const Expr* value,
                                  const DataType* target_type,
                                  const StructPatternTarget& target) {
  const Expr* pattern = nullptr;
  const DataType* owner = OwnerOfPattern(value, target_type, target, pattern);
  if (owner != nullptr)
    CheckStructPattern(pattern, owner->struct_members, target);
}

std::optional<int64_t> FoldPackedStructPattern(const Expr* pattern,
                                               const DataType& type,
                                               const TypedefMap& typedefs,
                                               const ScopeMap& scope) {
  if (pattern->kind != ExprKind::kAssignmentPattern ||
      !pattern->pattern_keys.empty())
    return std::nullopt;
  const std::vector<StructMember>* members = StructMembersOf(type, typedefs);
  if (members == nullptr || members->size() != pattern->elements.size())
    return std::nullopt;
  uint64_t value = 0;
  uint32_t total = 0;
  for (size_t i = 0; i < members->size(); ++i) {
    uint32_t width = EvalStructMemberWidth((*members)[i], typedefs);
    auto item = ConstEvalInt(pattern->elements[i], scope);
    if (!item || total + width > 63) return std::nullopt;
    uint64_t mask = (uint64_t{1} << width) - 1;
    value = (value << width) | (static_cast<uint64_t>(*item) & mask);
    total += width;
  }
  return static_cast<int64_t>(value);
}

}  // namespace delta
