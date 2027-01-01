#include "elaborator/type_key_match.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string_view>
#include <tuple>
#include <vector>

#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/net_data_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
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

bool ElementsMatch(const DataType& key, const DataType& type,
                   const TypeKeyScope& scope) {
  std::vector<std::string_view> names;
  const DataType* k = FollowTypedefs(key, scope.types.typedefs, names);
  const DataType* t = FollowTypedefs(type, scope.types.typedefs, names);
  if (k == nullptr || t == nullptr) return false;
  const std::optional<IntegralShape> kKeyShape =
      IntegralShapeOf(*k, scope.constants);
  if (!kKeyShape) return TypesMatch(*k, *t, scope.constants);
  const std::optional<IntegralShape> kShape =
      IntegralShapeOf(*t, scope.constants);
  return kShape && SameShape(*kKeyShape, *kShape);
}

}  // namespace

bool IsTypeKey(std::string_view key, const TypedefMap& typedefs) {
  return IsTypeKeyword(key) || typedefs.count(key) != 0;
}

UnpackedArrayType ArrayTypeOfKey(std::string_view key,
                                 const TypeShapeTables& types) {
  return WithTypedefDims(TypeNameToDataType(key), {}, types);
}

bool TypeKeyMatchesType(std::string_view key, const UnpackedArrayType& type,
                        const TypeKeyScope& scope) {
  return UnpackedArrayTypesMatch(
             ArrayTypeOfKey(key, scope.types),
             WithTypedefDims(type.element, type.dims, scope.types), scope.types,
             scope.constants,
             [&scope](const DataType& a, const DataType& b) {
               return ElementsMatch(a, b, scope);
             })
      .value_or(true);
}

static bool MatchesAtSomeDepth(std::span<const std::string_view> keys,
                               UnpackedArrayType& part,
                               const TypeKeyScope& scope) {
  const auto kMatchesPart = [&](std::string_view key) {
    return TypeKeyMatchesType(key, part, scope);
  };
  bool matched = std::ranges::any_of(keys, kMatchesPart);
  while (!matched && !part.dims.empty()) {
    part.dims.erase(part.dims.begin());
    matched = std::ranges::any_of(keys, kMatchesPart);
  }
  return matched;
}

static const DataType* StructureOf(const UnpackedArrayType& part,
                                   const TypeKeyScope& scope) {
  std::vector<std::string_view> names;
  const DataType* own =
      FollowTypedefs(part.element, scope.types.typedefs, names);
  return own != nullptr && own->kind == DataTypeKind::kStruct ? own : nullptr;
}

static UnpackedArrayType TypeOfMember(const StructMember& member) {
  return {MemberWrittenType(member),
          {member.unpacked_dims.begin(),
           member.unpacked_dims.end() -
               static_cast<std::ptrdiff_t>(member.adopted_unpacked_dims)}};
}

bool TypeKeyReachesType(std::string_view key, const UnpackedArrayType& type,
                        const TypeKeyScope& scope) {
  UnpackedArrayType part =
      WithTypedefDims(type.element, type.dims, scope.types);
  if (MatchesAtSomeDepth({&key, 1}, part, scope)) return true;
  const DataType* own = StructureOf(part, scope);
  return own != nullptr &&
         std::ranges::any_of(own->struct_members, [&](const StructMember& m) {
           return TypeKeyReachesMember(key, m, scope);
         });
}

bool TypeKeyReachesMember(std::string_view key, const StructMember& member,
                          const TypeKeyScope& scope) {
  return TypeKeyReachesType(key, TypeOfMember(member), scope);
}

bool TypeKeysCoverType(std::span<const std::string_view> keys,
                       const UnpackedArrayType& type,
                       const TypeKeyScope& scope) {
  UnpackedArrayType part =
      WithTypedefDims(type.element, type.dims, scope.types);
  if (MatchesAtSomeDepth(keys, part, scope)) return true;
  const DataType* own = StructureOf(part, scope);
  return own != nullptr &&
         std::ranges::all_of(own->struct_members, [&](const StructMember& m) {
           return TypeKeysCoverMember(keys, m, scope);
         });
}

bool TypeKeysCoverMember(std::span<const std::string_view> keys,
                         const StructMember& member,
                         const TypeKeyScope& scope) {
  return TypeKeysCoverType(keys, TypeOfMember(member), scope);
}

}  // namespace delta
