#pragma once

#include <cstdint>
#include <functional>
#include <optional>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/net_data_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_type.h"

namespace delta {

struct Expr;
struct ModuleItem;

struct DeclaredValue {
  DataType type;
  std::vector<Expr*> dims = {};
  const ModuleItem* outer_item = nullptr;
};

struct TypedIterator {
  std::string_view name;
  std::string_view index_method;
  std::optional<DataType> index;
  const TypedIterator* outer;
};

struct ExprTypeScope {
  std::function<std::optional<DeclaredValue>(std::string_view)> value_named;
  std::function<std::optional<DeclaredValue>(const Expr*)> call_returns;
  std::function<std::optional<DataType>(const Expr*)> type_ref;
  const TypedefMap& typedefs;
  const ScopeMap& constants;
  Arena& arena;
  const TypedIterator* iterator = nullptr;
  const TypeShapeTables* array_tables = nullptr;
  std::function<std::optional<UnpackedArrayType>(const DataType&,
                                                 std::string_view)>
      class_member = {};
  std::function<std::optional<DeclaredValue>(std::string_view prefix,
                                             std::string_view name)>
      scoped_value = {};
  std::function<std::optional<DataType>(const Expr*)> cast_type = {};
  std::function<std::optional<DataType>(std::string_view)> named_type = {};
  std::function<std::optional<DeclaredValue>(const Expr*)> value_of = {};
};

bool IsPathToAValue(const Expr& e);

const DataType* PackedArrayType(const DataType& type,
                                const TypedefMap& typedefs);

DataType PackedElement(const DataType& array);

std::vector<uint32_t> BitsBySelects(const DataType& type,
                                    const std::vector<Expr*>& dims,
                                    const TypeShapeTables& tables,
                                    const ScopeMap& constants);

DataType VectorType(uint32_t width, bool is_signed, bool four_state,
                    Arena& arena);

std::optional<DataType> ExprSelfType(const Expr* expr,
                                     const ExprTypeScope& scope);

std::optional<UnpackedArrayType> ExprSelfArrayType(const Expr* expr,
                                                   const ExprTypeScope& scope);

}  // namespace delta
