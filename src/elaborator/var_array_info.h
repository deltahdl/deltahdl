#pragma once

#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

#include "elaborator/type_eval.h"
#include "parser/ast_type.h"

namespace delta {

struct Expr;

struct VarArrayInfo {
  struct DeclaredDim {
    int64_t left = 0;
    int64_t right = 0;

    [[nodiscard]] bool IsDescending() const { return left >= right; }
  };

  DataTypeKind elem_type = DataTypeKind::kImplicit;
  uint32_t unpacked_size = 0;
  uint32_t num_unpacked_dims = 0;
  uint32_t elem_width = 0;
  bool elem_is_signed = false;
  bool elem_is_4state = true;
  bool is_dynamic = false;
  bool is_assoc = false;
  std::string_view assoc_index_type;
  std::vector<uint32_t> dim_sizes;
  std::vector<DeclaredDim> declared_dims;
  bool is_queue = false;
  bool elements_are_queues = false;
  std::vector<std::optional<uint32_t>> unpacked_shape = {};
  std::string_view elem_type_name = {};
  bool elem_is_unpacked_aggregate = false;
  const DataType* elem_data_type = nullptr;
  const DataType* elem_aggregate = nullptr;
  std::vector<std::optional<uint32_t>> elem_unpacked_shape = {};
  std::vector<std::optional<uint32_t>> own_unpacked_shape = {};
  const Expr* assoc_index_dim = nullptr;

  [[nodiscard]] ElementTypeInfo Element() const {
    return {elem_type,      elem_width,     elem_is_signed,     elem_is_4state,
            elem_type_name, elem_aggregate, elem_unpacked_shape};
  }
};

}  // namespace delta
