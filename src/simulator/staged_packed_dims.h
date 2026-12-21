#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

#include "common/packed_range.h"
#include "simulator/variable.h"

namespace delta {

class Arena;
class SimContext;
struct DataType;

uint64_t PackedDimsSpan(const std::vector<PackedRange>& dims);

struct StagedType {
  const DataType* type = nullptr;
  std::string_view scope;
};

StagedType StagedTypeBehind(const DataType& type, const SimContext& ctx);

struct NamedTypeRef {
  std::string_view scope;
  std::string_view name;
  std::string_view outer_scope;
};

std::vector<PackedRange> NamedTypePackedDims(const NamedTypeRef& named,
                                             SimContext& ctx, Arena& arena);

std::vector<PackedRange> DeclaredTypePackedDims(const DataType& type,
                                                std::string_view scope,
                                                SimContext& ctx, Arena& arena);

std::optional<PackedLevel> PackedDimsLevel(const std::vector<PackedRange>& dims,
                                           size_t depth);

}  // namespace delta
