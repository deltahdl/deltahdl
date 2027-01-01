#pragma once

#include <optional>

#include "elaborator/packed_levels.h"
#include "parser/ast_type.h"

namespace delta {

class Arena;
struct ScopedValue;
class ValueScopes;

struct OperandPlaces {
  const ValueScopes& scopes;
  const PlaceReader& around;
  Arena& arena;
};

std::optional<DataType> OperandType(const ScopedValue& type,
                                    const OperandPlaces& places);

}  // namespace delta
