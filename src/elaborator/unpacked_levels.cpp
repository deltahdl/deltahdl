#include "elaborator/unpacked_levels.h"

#include <optional>
#include <utility>

#include "elaborator/argument_place.h"
#include "elaborator/packed_levels.h"
#include "elaborator/queue_dim.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/value_scopes.h"

namespace delta {

UnpackedLevel UnpackedLevelOf(const UnpackedDimension& dimension,
                              const ValueScopes& scopes,
                              const PlaceReader& around) {
  const auto& [kSize, kWhere] = dimension;
  if (kSize == nullptr) return {.kind = UnpackedKind::kDynamic};
  if (IsQueueDim(kSize)) return {.kind = UnpackedKind::kQueue};
  if (IsWildcardDim(kSize)) return {.kind = UnpackedKind::kAssociative};
  std::optional<ScopedValue> index = scopes.IndexTypeOf(*kSize, *kWhere);
  if (index)
    return {.kind = UnpackedKind::kAssociative, .index = std::move(index)};
  const ArgumentSurroundings kAround = around(*kWhere);
  const ArgumentPlace kPlace(kAround);
  return {.kind = UnpackedKind::kFixed,
          .bounds = FixedBounds(kSize, kAround.constants)};
}

}  // namespace delta
