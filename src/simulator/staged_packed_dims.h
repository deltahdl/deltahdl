#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

#include "common/packed_range.h"
#include "simulator/variable.h"

namespace delta {

class Arena;
class SimContext;
struct DataType;
struct Expr;

uint64_t PackedDimsSpan(const std::vector<PackedRange>& dims);

std::vector<std::pair<Expr*, Expr*>> PackedDimsWrittenOn(const DataType& type);

struct StagedType {
  const DataType* type = nullptr;
  std::string_view scope;
};

StagedType StagedTypeBehind(const DataType& type, const SimContext& ctx);

class SignedPartFinder {
 public:
  void Pass(const DataType& type);
  [[nodiscard]] std::optional<size_t> Found(const SimContext& ctx) const;

 private:
  size_t selects_ = 0;
  const DataType* last_ = nullptr;
};

std::optional<size_t> SignedPartDepth(const DataType& type,
                                      std::string_view scope,
                                      const SimContext& ctx);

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
