#pragma once

#include <optional>

#include "elaborator/packed_levels.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/value_scopes.h"

namespace delta {

struct UnpackedLevel {
  UnpackedKind kind = UnpackedKind::kFixed;
  std::optional<FixedRange> bounds = std::nullopt;
  std::optional<ScopedValue> index = std::nullopt;
};

UnpackedLevel UnpackedLevelOf(const UnpackedDimension& dimension,
                              const ValueScopes& scopes,
                              const PlaceReader& around);

}  // namespace delta
