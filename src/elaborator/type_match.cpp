#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>

#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

static bool HasPredefinedWidth(DataTypeKind kind) {
  switch (kind) {
    case DataTypeKind::kByte:
    case DataTypeKind::kShortint:
    case DataTypeKind::kInt:
    case DataTypeKind::kLongint:
    case DataTypeKind::kInteger:
    case DataTypeKind::kTime:
      return true;
    default:
      return false;
  }
}

bool IsIntegerVectorType(DataTypeKind kind) {
  return kind == DataTypeKind::kBit || kind == DataTypeKind::kLogic ||
         kind == DataTypeKind::kReg;
}

static DataTypeKind CanonKind(DataTypeKind k) {
  if (k == DataTypeKind::kReg) return DataTypeKind::kLogic;
  return k == DataTypeKind::kRealtime ? DataTypeKind::kReal : k;
}

static bool VectorMatchesPredef(const DataType& vec, const DataType& predef,
                                const ScopeMap& scope) {
  if (Is4stateType(vec.kind) != Is4stateType(predef.kind)) return false;
  if (!vec.packed_dim_left || !vec.packed_dim_right) return false;
  if (!vec.extra_packed_dims.empty()) return false;
  auto left = ConstEvalInt(vec.packed_dim_left, scope);
  auto right = ConstEvalInt(vec.packed_dim_right, scope);
  if (!left || !right || *right != 0 || *left < 0) return false;
  auto vec_width = static_cast<uint32_t>(*left + 1);
  return vec_width == EvalTypeWidth(predef);
}

static bool SameBound(const Expr* a, const Expr* b, const ScopeMap& scope) {
  if ((a == nullptr) != (b == nullptr)) return false;
  if (a == nullptr) return true;
  auto va = ConstEvalInt(a, scope);
  auto vb = ConstEvalInt(b, scope);
  return !va || !vb || *va == *vb;
}

static bool SamePackedBounds(const DataType& a, const DataType& b,
                             const ScopeMap& scope) {
  if (!SameBound(a.packed_dim_left, b.packed_dim_left, scope) ||
      !SameBound(a.packed_dim_right, b.packed_dim_right, scope))
    return false;
  if (a.extra_packed_dims.size() != b.extra_packed_dims.size()) return false;
  for (size_t i = 0; i < a.extra_packed_dims.size(); ++i) {
    if (!SameBound(a.extra_packed_dims[i].first, b.extra_packed_dims[i].first,
                   scope) ||
        !SameBound(a.extra_packed_dims[i].second, b.extra_packed_dims[i].second,
                   scope))
      return false;
  }
  return true;
}

static bool SameSpecializedScope(const SpecializedScope& a,
                                 const SpecializedScope& b) {
  return a.values == b.values &&
         std::ranges::equal(a.types, b.types,
                            [](const DataType& x, const DataType& y) {
                              return TypesMatch(x, y);
                            });
}

bool OriginsAgree(const TypeOrigin& a, const TypeOrigin& b) {
  if (a.specialization != nullptr && b.specialization != nullptr &&
      !SameSpecializedScope(*a.specialization, *b.specialization))
    return false;
  if (a.instance.empty() || b.instance.empty()) return true;
  return a.instance == b.instance && a.block == b.block;
}

static bool SameDeclaration(const DataType& a, const DataType& b) {
  bool declared = a.kind == DataTypeKind::kEnum ||
                  a.kind == DataTypeKind::kStruct ||
                  a.kind == DataTypeKind::kUnion;
  if (!declared) return true;
  return a.decl_loc.file_id == b.decl_loc.file_id &&
         a.decl_loc.line == b.decl_loc.line &&
         a.decl_loc.column == b.decl_loc.column &&
         OriginsAgree(a.origin, b.origin);
}

bool TypesMatch(const DataType& a, const DataType& b) {
  return TypesMatch(a, b, ScopeMap{});
}

bool TypesMatch(const DataType& a, const DataType& b, const ScopeMap& scope) {
  if (a.is_signed != b.is_signed) return false;

  if (CanonKind(a.kind) == CanonKind(b.kind)) {
    if (a.kind == DataTypeKind::kNamed)
      return FirstNameOf(a.type_name) == FirstNameOf(b.type_name);
    return SameDeclaration(a, b) && SamePackedBounds(a, b, scope);
  }

  if (IsIntegerVectorType(a.kind) && HasPredefinedWidth(b.kind)) {
    return VectorMatchesPredef(a, b, scope);
  }
  if (HasPredefinedWidth(a.kind) && IsIntegerVectorType(b.kind)) {
    return VectorMatchesPredef(b, a, scope);
  }
  return false;
}

static bool IsPackedOrIntegral(const DataType& dtype) {
  if (IsIntegralType(dtype.kind)) return true;
  if ((dtype.kind == DataTypeKind::kStruct ||
       dtype.kind == DataTypeKind::kUnion) &&
      (dtype.is_packed || dtype.is_soft))
    return true;
  return false;
}

static bool Is4stateForEquivalence(const DataType& dtype) {
  if (Is4stateType(dtype.kind)) return true;
  if (dtype.kind == DataTypeKind::kStruct ||
      dtype.kind == DataTypeKind::kUnion) {
    for (const auto& m : dtype.struct_members) {
      if (Is4stateType(m.type_kind)) return true;
    }
  }
  return false;
}

bool TypesEquivalent(const DataType& a, const DataType& b) {
  if (TypesMatch(a, b)) return true;

  if (a.kind == DataTypeKind::kEnum || b.kind == DataTypeKind::kEnum) {
    return false;
  }
  if (!IsPackedOrIntegral(a) || !IsPackedOrIntegral(b)) return false;
  uint32_t wa = EvalTypeWidth(a);
  uint32_t wb = EvalTypeWidth(b);
  if (wa != wb || wa == 0 || a.is_signed != b.is_signed) return false;
  return Is4stateForEquivalence(a) == Is4stateForEquivalence(b);
}

static bool IsUnpackedAggregateElement(const ElementTypeInfo& e) {
  return e.aggregate != nullptr && !IsPackedOrIntegral(*e.aggregate);
}

static bool IsPackedElement(const ElementTypeInfo& e) {
  return IsIntegralType(e.kind) || e.aggregate != nullptr;
}

static bool SameElementShape(const ElementTypeInfo& a,
                             const ElementTypeInfo& b) {
  return std::ranges::equal(
      a.unpacked_shape, b.unpacked_shape,
      [](std::optional<uint32_t> x, std::optional<uint32_t> y) {
        return !x || !y || *x == *y;
      });
}

bool ElementTypesEquivalent(const ElementTypeInfo& a,
                            const ElementTypeInfo& b) {
  if (!SameElementShape(a, b)) return false;
  if (a.kind == DataTypeKind::kNamed || b.kind == DataTypeKind::kNamed) {
    return a.kind == b.kind && a.type_name == b.type_name;
  }
  if (IsUnpackedAggregateElement(a) || IsUnpackedAggregateElement(b)) {
    return IsUnpackedAggregateElement(a) && IsUnpackedAggregateElement(b) &&
           TypesEquivalent(*a.aggregate, *b.aggregate);
  }
  if (CanonKind(a.kind) == CanonKind(b.kind) && a.is_signed == b.is_signed &&
      a.width == b.width && a.is_4state == b.is_4state) {
    return true;
  }

  if (IsPackedElement(a) && IsPackedElement(b)) {
    return a.width == b.width && a.width > 0 && a.is_signed == b.is_signed &&
           a.is_4state == b.is_4state;
  }
  return false;
}

static bool IsRealKind(DataTypeKind kind) {
  return kind == DataTypeKind::kReal || kind == DataTypeKind::kShortreal ||
         kind == DataTypeKind::kRealtime;
}

bool IsAssignmentCompatible(const DataType& a, const DataType& b) {
  if (TypesEquivalent(a, b)) return true;
  if (b.kind == DataTypeKind::kEnum) return false;
  const bool kFromNumber = IsPackedOrIntegral(a) || IsRealKind(a.kind);
  const bool kToNumber = IsPackedOrIntegral(b) || IsRealKind(b.kind);
  return kFromNumber && kToNumber;
}

bool IsCastCompatible(const DataType& a, const DataType& b) {
  return IsAssignmentCompatible(a, b) ||
         (IsIntegralType(a.kind) && b.kind == DataTypeKind::kEnum);
}

}  // namespace delta
