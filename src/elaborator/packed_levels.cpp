#include "elaborator/packed_levels.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>

#include "elaborator/argument_place.h"
#include "elaborator/const_eval.h"
#include "elaborator/type_eval.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool IsOtherBound(const std::optional<std::int64_t>& a,
                  const std::optional<std::int64_t>& b) {
  return a.has_value() && b.has_value() && *a != *b;
}

bool IsOtherLevel(const PackedLevel& a, const PackedLevel& b) {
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

}  // namespace

bool IsPackedVector(const DataType& type) {
  return IsIntegerVectorType(type.kind) || HasPredefinedWidth(type.kind);
}

PackedLevels PackedLevelsOf(const ScopedValue& type,
                            const RtlirModule* instance,
                            const ValueScopes& scopes,
                            const ConstantsOfDesign& design) {
  const DataType& element = *type.written;
  PackedLevels shape{.four_state = Is4stateType(element.kind)};
  for (const PackedOver* at = type.packed_over; at != nullptr; at = at->inner) {
    AddDimensionsOf(
        *at->type, SurroundingsOf(*at->where, instance, scopes, design), shape);
  }
  const auto kSelected =
      static_cast<std::ptrdiff_t>(shape.levels.size() - type.packed);
  shape.levels.erase(shape.levels.begin(), shape.levels.begin() + kSelected);
  const std::size_t kOwn = shape.levels.size();
  if (HasPredefinedWidth(element.kind)) {
    shape.levels.push_back({.left = EvalTypeWidth(element) - 1, .right = 0});
  } else {
    AddDimensionsOf(
        element, SurroundingsOf(*type.where, instance, scopes, design), shape);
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
         !std::ranges::equal(a.levels, b.levels,
                             [](const PackedLevel& x, const PackedLevel& y) {
                               return !IsOtherLevel(x, y);
                             });
}

}  // namespace delta
