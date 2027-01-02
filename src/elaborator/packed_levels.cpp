#include "elaborator/packed_levels.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <optional>
#include <span>

#include "elaborator/argument_place.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/type_eval.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool IsOtherBound(const std::optional<std::int64_t>& a,
                  const std::optional<std::int64_t>& b) {
  return a.has_value() && b.has_value() && *a != *b;
}

bool IsOtherLevel(const PackedLevelBounds& a, const PackedLevelBounds& b) {
  return a.is_signed != b.is_signed || IsOtherBound(a.left, b.left) ||
         IsOtherBound(a.right, b.right);
}

void AddDimensionsOf(const DataType& type, const ArgumentSurroundings& around,
                     PackedLevels& shape) {
  if (type.packed_dim_left == nullptr) return;
  const ArgumentPlace kPlace(around);
  const auto kAdd = [&](const Expr* left, const Expr* right) {
    shape.levels.push_back({.left = ConstEvalInt(left, around.constants),
                            .right = ConstEvalInt(right, around.constants)});
  };
  kAdd(type.packed_dim_left, type.packed_dim_right);
  for (const auto& [kLeft, kRight] : type.extra_packed_dims)
    kAdd(kLeft, kRight);
}

std::size_t OwnPackedDimensions(const DataType& type) {
  const bool kHasThem =
      WritesAStructure(type) && type.packed_dim_left != nullptr;
  return kHasThem ? 1 + type.extra_packed_dims.size() : 0;
}

}  // namespace

bool IsPackedVector(const DataType& type) {
  return IsIntegerVectorType(type.kind) || HasPredefinedWidth(type.kind);
}

bool IsSignedAsWritten(const ScopedValue& type) {
  return type.written->is_signed &&
         type.packed == OwnPackedDimensions(*type.written);
}

PackedLevels PackedLevelsOf(const ScopedValue& type,
                            const PlaceReader& around) {
  const DataType& element = *type.written;
  PackedLevels shape{.four_state = Is4stateType(element.kind)};
  for (const PackedOver* at = type.packed_over; at != nullptr; at = at->inner) {
    AddDimensionsOf(*at->type, around(*at->where), shape);
  }
  const auto kSelected =
      static_cast<std::ptrdiff_t>(shape.levels.size() - type.packed);
  shape.levels.erase(shape.levels.begin(), shape.levels.begin() + kSelected);
  const std::size_t kOwn = shape.levels.size();
  if (WritesAStructure(element)) return shape;
  if (HasPredefinedWidth(element.kind)) {
    shape.levels.push_back({.left = EvalTypeWidth(element) - 1, .right = 0});
  } else {
    AddDimensionsOf(element, around(*type.where), shape);
  }
  if (shape.levels.size() > kOwn) {
    shape.levels[kOwn].is_signed = element.is_signed;
  } else {
    shape.is_signed_bit = element.is_signed;
  }
  return shape;
}

bool AreOtherLevels(const PackedLevels& a, const PackedLevels& b) {
  return a.four_state != b.four_state || a.is_signed_bit != b.is_signed_bit ||
         !std::ranges::equal(
             a.levels, b.levels,
             [](const PackedLevelBounds& x, const PackedLevelBounds& y) {
               return !IsOtherLevel(x, y);
             });
}

std::optional<ParamTypeShape> PackedShapeOf(const ScopedValue& type,
                                            const ParamTypeShape& element,
                                            const PlaceReader& around) {
  const PackedLevels kPacked = PackedLevelsOf(type, around);
  const bool kIsVector = IsPackedVector(*type.written);
  ParamTypeShape shape = element;
  if (kIsVector) shape.width = 1;
  const std::size_t kOwn = OwnPackedDimensions(*type.written);
  const std::size_t kCounted =
      kIsVector ? kPacked.levels.size() : type.packed - kOwn;
  for (const PackedLevelBounds& level :
       std::span(kPacked.levels).first(kCounted)) {
    if (!level.left || !level.right) return std::nullopt;
    shape.width *=
        static_cast<std::uint32_t>(std::abs(*level.left - *level.right)) + 1;
  }
  if (type.packed != kOwn) shape.is_signed = false;
  return shape;
}

}  // namespace delta
