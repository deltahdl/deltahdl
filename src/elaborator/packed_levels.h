#pragma once

#include <cstdint>
#include <functional>
#include <optional>
#include <vector>

#include "elaborator/value_scopes.h"

namespace delta {

struct ArgumentSurroundings;
struct DataType;
struct ParamTypeShape;

struct PackedLevelBounds {
  std::optional<std::int64_t> left = std::nullopt;
  std::optional<std::int64_t> right = std::nullopt;
  bool is_signed = false;
};

struct PackedLevels {
  bool four_state = false;
  bool is_signed_bit = false;
  std::vector<PackedLevelBounds> levels = {};
};

bool IsPackedVector(const DataType& type);

using PlaceReader = std::function<ArgumentSurroundings(const NameScope&)>;

bool IsSignedAsWritten(const ScopedValue& type);

PackedLevels PackedLevelsOf(const ScopedValue& type, const PlaceReader& around);

bool AreOtherLevels(const PackedLevels& a, const PackedLevels& b);

std::optional<ParamTypeShape> PackedShapeOf(const ScopedValue& type,
                                            const ParamTypeShape& element,
                                            const PlaceReader& around);

}  // namespace delta
