#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/packed_range.h"
#include "elaborator/const_eval.h"
#include "elaborator/net_data_type.h"
#include "elaborator/unpacked_array_type.h"

namespace delta {

class Arena;
struct RtlirModule;

struct OperandBits {
  uint64_t low = 0;
  uint64_t width = 0;
};

struct StorageStep {
  std::string_view member;
  int64_t lo = 0;
  int64_t hi = 0;
};

using StoragePath = std::vector<StorageStep>;

struct StorageMember;

struct StorageShape {
  std::vector<std::optional<PackedRange>> dims;
  std::size_t unpacked_dims = 0;
  uint64_t element_width = 1;
  bool shares_bits = false;
  std::vector<StorageMember> members;
};

struct StorageMember {
  std::string_view name;
  uint64_t low = 0;
  StorageShape shape;
};

struct StorageMeasures {
  const TypeShapeTables& tables;
  const ScopeMap& constants;
  Arena& arena;
};

StorageShape StorageOf(const UnpackedArrayType& value,
                       const StorageMeasures& in);

std::optional<OperandBits> BitsAt(const StoragePath& path,
                                  const StorageShape& whole);

StoragePath PathWritten(std::string_view steps);

std::string PartByStorage(std::string_view steps, const StorageShape& whole);

const StorageShape& StorageOfObject(const RtlirModule& mod,
                                    std::string_view name);

}  // namespace delta
