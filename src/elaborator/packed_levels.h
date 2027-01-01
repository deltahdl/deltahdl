#pragma once

#include <cstdint>
#include <functional>
#include <optional>
#include <vector>

#include "elaborator/value_scopes.h"

namespace delta {

struct ArgumentSurroundings;
struct DataType;

struct PackedLevel {
  std::optional<std::int64_t> left = std::nullopt;
  std::optional<std::int64_t> right = std::nullopt;
  bool is_signed = false;
};

struct PackedLevels {
  bool four_state = false;
  bool is_signed_bit = false;
  std::vector<PackedLevel> levels = {};
};

bool IsPackedVector(const DataType& type);

using PlaceReader = std::function<ArgumentSurroundings(const NameScope&)>;

PackedLevels PackedLevelsOf(const ScopedValue& type, const PlaceReader& around);

bool AreOtherLevels(const PackedLevels& a, const PackedLevels& b);

}  // namespace delta
