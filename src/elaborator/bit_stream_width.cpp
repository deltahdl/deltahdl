#include "elaborator/bit_stream_width.h"

#include <cstdint>
#include <cstdlib>
#include <optional>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/type_eval.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

std::optional<uint32_t> FixedDimElementCount(const Expr* dim,
                                             const ScopeMap& scope) {
  if (dim == nullptr) return std::nullopt;
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon) {
    auto left = ConstEvalInt(dim->lhs, scope);
    auto right = ConstEvalInt(dim->rhs, scope);
    if (!left || !right) return std::nullopt;
    return static_cast<uint32_t>(std::abs(*left - *right) + 1);
  }
  auto size = ConstEvalInt(dim, scope);
  if (!size || *size <= 0) return std::nullopt;
  return static_cast<uint32_t>(*size);
}

uint32_t FixedUnpackedElementCount(const std::vector<Expr*>& dims) {
  const ScopeMap kNoParameters;
  uint32_t count = 1;
  for (const Expr* dim : dims) {
    auto elements = FixedDimElementCount(dim, kNoParameters);
    if (!elements) return 0;
    count *= *elements;
  }
  return count;
}

namespace {

uint32_t MemberBitStreamWidth(const StructMember& m,
                              const TypedefMap& typedefs) {
  if (m.type_kind == DataTypeKind::kString) return 0;
  const DataType* member_type =
      m.nested_type != nullptr ? m.nested_type : MemberNamedType(m, typedefs);
  uint32_t element = member_type == nullptr
                         ? EvalStructMemberWidth(m, typedefs)
                         : BitStreamTypeWidth(*member_type, typedefs);
  return element * FixedUnpackedElementCount(m.unpacked_dims);
}

}  // namespace

uint32_t BitStreamTypeWidth(const DataType& type, const TypedefMap& typedefs) {
  const DataType* end = TypeAtChainEnd(type, typedefs);
  if (end == nullptr) return 0;
  if (end->kind != DataTypeKind::kStruct || end->is_packed)
    return EvalTypeWidth(*end, typedefs);
  uint32_t total = 0;
  for (const StructMember& m : end->struct_members) {
    uint32_t member = MemberBitStreamWidth(m, typedefs);
    if (member == 0) return 0;
    total += member;
  }
  return total;
}

}  // namespace delta
