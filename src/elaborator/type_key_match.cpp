#include "elaborator/type_key_match.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <optional>
#include <span>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/net_data_type.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct IntegralShape {
  bool four_state;
  bool is_signed;
  int64_t left;
  int64_t right;
};

bool SameShape(const IntegralShape& a, const IntegralShape& b) {
  return std::tie(a.four_state, a.is_signed, a.left, a.right) ==
         std::tie(b.four_state, b.is_signed, b.left, b.right);
}

struct IntegerAtom {
  DataTypeKind kind;
  bool four_state;
  int64_t left;
};

constexpr std::array<IntegerAtom, 6> kIntegerAtoms = {{
    {DataTypeKind::kByte, false, 7},
    {DataTypeKind::kShortint, false, 15},
    {DataTypeKind::kInt, false, 31},
    {DataTypeKind::kLongint, false, 63},
    {DataTypeKind::kInteger, true, 31},
    {DataTypeKind::kTime, true, 63},
}};

std::optional<IntegralShape> IntegralShapeOf(const DataType& t,
                                             const ScopeMap& constants) {
  for (const IntegerAtom& atom : kIntegerAtoms) {
    if (atom.kind == t.kind)
      return IntegralShape{atom.four_state, t.is_signed, atom.left, 0};
  }
  if (t.kind != DataTypeKind::kBit && t.kind != DataTypeKind::kLogic &&
      t.kind != DataTypeKind::kReg)
    return std::nullopt;
  if (!t.extra_packed_dims.empty()) return std::nullopt;
  IntegralShape shape{t.kind != DataTypeKind::kBit, t.is_signed, 0, 0};
  if (t.packed_dim_left == nullptr) return shape;
  auto left = ConstEvalInt(t.packed_dim_left, constants);
  auto right = ConstEvalInt(t.packed_dim_right, constants);
  if (!left || !right) return std::nullopt;
  shape.left = *left;
  shape.right = *right;
  return shape;
}

}  // namespace

bool IsTypeKey(std::string_view key, const TypedefMap& typedefs) {
  return IsTypeKeyword(key) || typedefs.count(key) != 0;
}

bool TypeKeyMatchesType(std::string_view key, const DataType& type,
                        const TypedefMap& typedefs, const ScopeMap& constants) {
  std::vector<std::string_view> names;
  const DataType kKeyType = TypeNameToDataType(key);
  const DataType* k = FollowTypedefs(kKeyType, typedefs, names);
  const DataType* t = FollowTypedefs(type, typedefs, names);
  if (k == nullptr || t == nullptr) return false;
  const std::optional<IntegralShape> kKeyShape = IntegralShapeOf(*k, constants);
  if (!kKeyShape) return TypesMatch(*k, *t, constants);
  const std::optional<IntegralShape> kShape = IntegralShapeOf(*t, constants);
  return kShape && SameShape(*kKeyShape, *kShape);
}

bool TypeKeysCoverType(std::span<const std::string_view> keys,
                       const DataType& type, const TypedefMap& typedefs,
                       const ScopeMap& constants) {
  const auto kMatches = [&](std::string_view key) {
    return TypeKeyMatchesType(key, type, typedefs, constants);
  };
  if (std::ranges::any_of(keys, kMatches)) return true;
  std::vector<std::string_view> names;
  const DataType* own = FollowTypedefs(type, typedefs, names);
  return own != nullptr && own->kind == DataTypeKind::kStruct &&
         std::ranges::all_of(own->struct_members, [&](const StructMember& m) {
           return TypeKeysCoverMember(keys, m, typedefs, constants);
         });
}

bool TypeKeysCoverMember(std::span<const std::string_view> keys,
                         const StructMember& member, const TypedefMap& typedefs,
                         const ScopeMap& constants) {
  static const std::unordered_map<std::string_view, std::vector<Expr*>> kNoDims;
  static const std::unordered_set<std::string_view> kNoClasses;
  const TypeShapeTables kTables{typedefs, kNoDims, kNoClasses};
  const auto kFixed = [&kTables](const Expr* dim) {
    return IsFixedSizeUnpackedDim(dim, kTables);
  };
  return std::ranges::all_of(member.unpacked_dims, kFixed) &&
         TypeKeysCoverType(keys, MemberWrittenType(member), typedefs,
                           constants);
}

}  // namespace delta
