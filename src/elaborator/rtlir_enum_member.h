#pragma once

#include <cstdint>
#include <string_view>
#include <vector>

namespace delta {

struct DataType;
struct Expr;

struct RtlirEnumMember {
  std::string_view name;
  int64_t value = 0;
  const Expr* xz_value = nullptr;
  const DataType* enumeration = nullptr;
  std::string_view gen_block_prefix = {};
  const Expr* written = nullptr;
  bool holds_xz = false;
};

struct RtlirReferencedEnum {
  std::vector<RtlirEnumMember> members;
  uint32_t width = 32;
  bool is_4state = false;
  bool is_signed = false;
};

}  // namespace delta
