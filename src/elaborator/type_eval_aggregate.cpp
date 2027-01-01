#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_eval.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

static void StackPackedDims(const DataType& use, const TypedefMap& typedefs,
                            DataType& aggregate) {
  std::vector<std::pair<Expr*, Expr*>> dims;
  for (const DataType* at = &use; at != nullptr;
       at = at->kind == DataTypeKind::kNamed ? FindNamedType(*at, typedefs)
                                             : nullptr) {
    if (at->packed_dim_left == nullptr) continue;
    dims.emplace_back(at->packed_dim_left, at->packed_dim_right);
    dims.insert(dims.end(), at->extra_packed_dims.begin(),
                at->extra_packed_dims.end());
  }
  if (dims.empty()) return;
  aggregate.packed_dim_left = dims.front().first;
  aggregate.packed_dim_right = dims.front().second;
  aggregate.extra_packed_dims.assign(dims.begin() + 1, dims.end());
}

const DataType* ResolvedAggregateType(const DataType& dtype,
                                      const TypedefMap& typedefs,
                                      const ScopeMap& scope, Arena& arena) {
  const DataType* d = TypeAtChainEnd(dtype, typedefs);
  if (d == nullptr ||
      (d->kind != DataTypeKind::kStruct && d->kind != DataTypeKind::kUnion)) {
    return nullptr;
  }
  if (d->struct_members.empty()) return nullptr;
  auto* copy = arena.Create<DataType>(*d);
  StackPackedDims(dtype, typedefs, *copy);
  FoldMemberDims(*copy, scope, arena);
  ResolveNestedAggregateTypes(*copy, typedefs, arena, &scope);
  return copy;
}

bool WritesAStructure(const DataType& type) {
  return type.kind == DataTypeKind::kStruct ||
         type.kind == DataTypeKind::kUnion;
}

void GiveOrigin(DataType& type, const TypeOrigin& origin, Arena& arena) {
  type.origin = origin;
  for (StructMember& m : type.struct_members) {
    if (m.nested_type == nullptr || !WritesAStructure(*m.nested_type)) continue;
    auto* nested = arena.Create<DataType>(*m.nested_type);
    GiveOrigin(*nested, origin, arena);
    m.nested_type = nested;
  }
}

const DataType* NamedPackedVectorType(const DataType& dtype,
                                      const TypedefMap& typedefs,
                                      Arena& arena) {
  const DataType* d = &dtype;
  for (std::size_t steps = 0;
       d->kind == DataTypeKind::kNamed && steps <= typedefs.size(); ++steps) {
    if (d->packed_dim_left != nullptr) break;
    d = FindNamedType(*d, typedefs);
    if (d == nullptr) return nullptr;
  }
  if (d->kind == DataTypeKind::kEnum || d->packed_dim_left == nullptr)
    return nullptr;
  return arena.Create<DataType>(*d);
}

namespace {

constexpr std::size_t kFoldScratchBlockSize = 4096;

Expr* FoldedBound(Expr* bound, const ScopeMap& scope, Arena& arena) {
  if (bound == nullptr || bound->kind == ExprKind::kIntegerLiteral)
    return bound;
  std::optional<int64_t> value = ConstEvalInt(bound, scope);
  if (!value) return bound;
  auto* literal = arena.Create<Expr>();
  literal->kind = ExprKind::kIntegerLiteral;
  literal->int_val = static_cast<uint64_t>(*value);
  literal->range = bound->range;
  return literal;
}

Expr* FoldedUnpackedDim(Expr* dim, const ScopeMap& scope, Arena& arena) {
  if (dim == nullptr) return nullptr;
  bool is_range =
      dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon;
  if (!is_range && !IsQueueDim(dim)) return FoldedBound(dim, scope, arena);
  auto* folded = arena.Create<Expr>(*dim);
  if (is_range) folded->lhs = FoldedBound(dim->lhs, scope, arena);
  folded->rhs = FoldedBound(dim->rhs, scope, arena);
  return folded;
}

void FoldPackedBounds(Expr*& left, Expr*& right, const ScopeMap& scope,
                      Arena& arena) {
  left = FoldedBound(left, scope, arena);
  right = FoldedBound(right, scope, arena);
}

}  // namespace

void FoldUnpackedDims(std::vector<Expr*>& dims, const ScopeMap& scope,
                      Arena& arena) {
  for (Expr*& dim : dims) dim = FoldedUnpackedDim(dim, scope, arena);
}

void FoldMemberDims(DataType& type, const ScopeMap& scope, Arena& arena) {
  for (StructMember& m : type.struct_members) {
    FoldPackedBounds(m.packed_dim_left, m.packed_dim_right, scope, arena);
    for (auto& [left, right] : m.extra_packed_dims)
      FoldPackedBounds(left, right, scope, arena);
    FoldUnpackedDims(m.unpacked_dims, scope, arena);
    if (m.nested_type == nullptr) continue;
    auto* nested = arena.Create<DataType>(*m.nested_type);
    FoldTypeDims(*nested, scope, arena);
    m.nested_type = nested;
  }
}

void FoldTypeDims(DataType& type, const ScopeMap& scope, Arena& arena) {
  FoldPackedBounds(type.packed_dim_left, type.packed_dim_right, scope, arena);
  for (auto& [left, right] : type.extra_packed_dims)
    FoldPackedBounds(left, right, scope, arena);
  for (auto& [left, right] : type.enum_array_dims)
    FoldPackedBounds(left, right, scope, arena);
  FoldMemberDims(type, scope, arena);
}

void FoldEnumValues(DataType& type, const ScopeMap& scope, Arena& arena) {
  for (EnumMember& member : type.enum_members) {
    FoldPackedBounds(member.range_start, member.range_end, scope, arena);
    if (!ExprContainsXZ(member.value))
      member.value = FoldedBound(member.value, scope, arena);
  }
}

static uint32_t ScopedMemberStorageWidth(const StructMember& m,
                                         const TypedefMap& typedefs,
                                         const ScopeMap& scope) {
  const DataType* named =
      m.nested_type == nullptr ? MemberNamedType(m, typedefs) : nullptr;
  if (named == nullptr || IsDynamicArrayMember(m) ||
      IsAssocArrayMember(m, &typedefs)) {
    return StructMemberStorageWidth(m, typedefs);
  }
  return NamedMemberWidthIn(m, *named, typedefs, scope) *
         UnpackedMemberCount(m);
}

uint32_t FoldedMembersWidth(const DataType& dtype, const TypedefMap& typedefs,
                            const ScopeMap& scope) {
  Arena scratch(kFoldScratchBlockSize);
  DataType folded = dtype;
  FoldMemberDims(folded, scope, scratch);
  return CombinedMemberWidth(
      folded, [&typedefs, &scope](const StructMember& m) {
        return ScopedMemberStorageWidth(m, typedefs, scope);
      });
}

}  // namespace delta
