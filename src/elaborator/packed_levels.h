#pragma once

#include <cstdint>
#include <optional>
#include <vector>

#include "elaborator/value_scopes.h"

namespace delta {

struct ConstantsOfDesign;
struct DataType;
struct RtlirModule;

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

PackedLevels PackedLevelsOf(const ScopedValue& type,
                            const RtlirModule* instance,
                            const ValueScopes& scopes,
                            const ConstantsOfDesign& design);

bool AreOtherLevels(const PackedLevels& a, const PackedLevels& b);

}  // namespace delta
