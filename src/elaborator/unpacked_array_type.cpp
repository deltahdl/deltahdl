#include "elaborator/unpacked_array_type.h"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/net_data_type.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

std::optional<FixedRange> FixedBounds(const Expr* dim,
                                      const ScopeMap& constants) {
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon) {
    std::optional<int64_t> left = ConstEvalInt(dim->lhs, constants);
    std::optional<int64_t> right = ConstEvalInt(dim->rhs, constants);
    if (!left || !right) return std::nullopt;
    return FixedRange{*left, *right};
  }
  std::optional<int64_t> size = ConstEvalInt(dim, constants);
  if (!size || *size <= 0) return std::nullopt;
  return FixedRange{0, *size - 1};
}

bool IsWildcardDim(const Expr* dim) {
  return dim->kind == ExprKind::kIdentifier && dim->text == "*";
}

namespace {

std::optional<bool> SameIndexType(const Expr* a, const Expr* b,
                                  const TypeMatcher& match) {
  if (IsWildcardDim(a) || IsWildcardDim(b))
    return IsWildcardDim(a) && IsWildcardDim(b);
  std::optional<DataType> index_a = IndexDimType(a);
  std::optional<DataType> index_b = IndexDimType(b);
  if (!index_a || !index_b) return std::nullopt;
  return match(*index_a, *index_b);
}

std::optional<bool> SameUnpackedDim(const Expr* a, const Expr* b,
                                    const TypeShapeTables& tables,
                                    const ScopeMap& constants,
                                    const TypeMatcher& match) {
  const UnpackedKind kKind = UnpackedDimKind(a, tables);
  if (kKind != UnpackedDimKind(b, tables)) return false;
  if (kKind == UnpackedKind::kAssociative) return SameIndexType(a, b, match);
  if (kKind != UnpackedKind::kFixed) return true;
  auto bounds_a = FixedBounds(a, constants);
  auto bounds_b = FixedBounds(b, constants);
  if (!bounds_a || !bounds_b) return std::nullopt;
  return *bounds_a == *bounds_b;
}

}  // namespace

UnpackedKind UnpackedDimKind(const Expr* dim, const TypeShapeTables& tables) {
  if (dim == nullptr) return UnpackedKind::kDynamic;
  if (IsQueueDim(dim)) return UnpackedKind::kQueue;
  if (IsFixedSizeUnpackedDim(dim, tables)) return UnpackedKind::kFixed;
  return UnpackedKind::kAssociative;
}

DataType AssocDimType(const Expr& dim) {
  if (dim.kind == ExprKind::kTypeRef) return *dim.type_value;
  if (dim.kind == ExprKind::kMemberAccess) return TypeSpelledBy(&dim);
  DataType index = TypeNameToDataType(dim.text);
  if (index.kind == DataTypeKind::kNamed) return index;
  if (dim.op == TokenKind::kKwSigned) index.is_signed = true;
  if (dim.op == TokenKind::kKwUnsigned) index.is_signed = false;
  for (const Expr* packed : dim.elements) {
    if (index.packed_dim_left == nullptr) {
      index.packed_dim_left = packed->lhs;
      index.packed_dim_right = packed->rhs;
    } else {
      index.extra_packed_dims.emplace_back(packed->lhs, packed->rhs);
    }
  }
  return index;
}

std::optional<DataType> IndexDimType(const Expr* dim) {
  if (dim == nullptr) return std::nullopt;
  const bool kTyped =
      dim->kind == ExprKind::kTypeRef
          ? dim->type_value != nullptr
          : (dim->kind == ExprKind::kMemberAccess &&
             dim->is_scope_resolution) ||
                (dim->kind == ExprKind::kIdentifier && !IsWildcardDim(dim));
  if (!kTyped) return std::nullopt;
  return AssocDimType(*dim);
}

UnpackedArrayType WithTypedefDims(const DataType& element,
                                  std::vector<Expr*> dims,
                                  const TypeShapeTables& tables) {
  UnpackedArrayType array{element, dims};
  const std::vector<const DataType*> kChain =
      TypesInChain(element, tables.typedefs);
  for (std::size_t i = 1; i < kChain.size(); ++i) {
    const auto kWritten =
        tables.typedef_dims.find(NamedTypeKey(*kChain[i - 1]));
    if (kWritten == tables.typedef_dims.end()) continue;
    dims.insert(dims.end(), kWritten->second.begin(), kWritten->second.end());
    array = UnpackedArrayType{*kChain[i], dims};
  }
  return array;
}

std::optional<bool> UnpackedArrayTypesMatch(const UnpackedArrayType& a,
                                            const UnpackedArrayType& b,
                                            const TypeShapeTables& tables,
                                            const ScopeMap& constants,
                                            const TypeMatcher& match) {
  if (a.dims.size() != b.dims.size()) return false;
  for (size_t k = 0; k < a.dims.size(); ++k) {
    std::optional<bool> same =
        SameUnpackedDim(a.dims[k], b.dims[k], tables, constants, match);
    if (!same || !*same) return same;
  }
  return match(a.element, b.element);
}

}  // namespace delta
