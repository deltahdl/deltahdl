#include "elaborator/assoc_index_type.h"

#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

static bool ContainsRealType(const DataType& dtype, const TypedefMap& tds,
                             int depth = 0);

static bool StructMemberContainsRealType(const StructMember& m,
                                         const TypedefMap& tds, int depth) {
  if (IsRealType(m.type_kind)) return true;
  DataType named;
  named.kind = m.type_kind;
  named.type_name = m.type_name;
  named.scope_name = m.scope_name;
  named.outer_scope_names = m.outer_scope_names;
  const DataType* resolved = FindNamedType(named, tds);
  if (resolved != nullptr && ContainsRealType(*resolved, tds, depth + 1))
    return true;
  return m.nested_type != nullptr &&
         ContainsRealType(*m.nested_type, tds, depth + 1);
}

static bool ContainsRealType(const DataType& dtype, const TypedefMap& tds,
                             int depth) {
  if (depth > 16) return false;
  if (dtype.kind == DataTypeKind::kNamed) {
    const DataType* resolved = FindNamedType(dtype, tds);
    return resolved != nullptr && ContainsRealType(*resolved, tds, depth + 1);
  }
  if (IsRealType(dtype.kind)) return true;
  for (const auto& m : dtype.struct_members) {
    if (StructMemberContainsRealType(m, tds, depth)) return true;
  }
  return false;
}

std::string ScopedTypeKey(const Expr* dim) {
  if (dim->kind != ExprKind::kMemberAccess || !dim->is_scope_resolution) {
    return {};
  }
  return TypeChainKey(TypeSpelledBy(dim));
}

std::string TypeKeyName(const Expr* key) {
  if (key->kind == ExprKind::kIdentifier && key->scope_prefix == "$unit")
    return "$unit::" + std::string(key->text);
  std::string scoped = ScopedTypeKey(key);
  return scoped.empty() ? std::string(key->text) : scoped;
}

static bool IsWildcardIndex(const Expr* dim) {
  return dim->kind == ExprKind::kIdentifier && dim->text == "*";
}

static std::optional<DataType> ResolvedIndexType(const Expr* dim,
                                                 const TypedefMap& typedefs) {
  std::optional<DataType> index = IndexDimType(dim);
  for (int depth = 0;
       index && index->kind == DataTypeKind::kNamed && depth < 16; ++depth) {
    auto it = typedefs.find(TypeChainKey(*index));
    if (it == typedefs.end()) break;
    index = it->second;
  }
  return index;
}

template <typename Compare>
static bool IndexTypesAgree(const Expr* a, const Expr* b,
                            const TypedefMap& typedefs, Compare compare) {
  if (a == nullptr || b == nullptr) return a == b;
  if (IsWildcardIndex(a) || IsWildcardIndex(b)) {
    return IsWildcardIndex(a) && IsWildcardIndex(b);
  }
  std::optional<DataType> index_a = ResolvedIndexType(a, typedefs);
  std::optional<DataType> index_b = ResolvedIndexType(b, typedefs);
  if (!index_a || !index_b) return false;
  if (index_a->kind == DataTypeKind::kNamed ||
      index_b->kind == DataTypeKind::kNamed) {
    return index_a->kind == index_b->kind &&
           TypeChainKey(*index_a) == TypeChainKey(*index_b);
  }
  return compare(*index_a, *index_b);
}

bool IndexTypesMatch(const Expr* a, const Expr* b, const TypedefMap& typedefs) {
  return IndexTypesAgree(
      a, b, typedefs,
      [](const DataType& x, const DataType& y) { return TypesMatch(x, y); });
}

bool IndexTypesEquivalent(const Expr* a, const Expr* b,
                          const TypedefMap& typedefs) {
  return IndexTypesAgree(a, b, typedefs,
                         [](const DataType& x, const DataType& y) {
                           return TypesEquivalent(x, y);
                         });
}

static bool IsRealIndexType(const Expr* dim, const TypedefMap& typedefs) {
  if (dim == nullptr) return false;
  if (dim->kind == ExprKind::kTypeRef) {
    return ContainsRealType(*dim->type_value, typedefs);
  }
  const std::string kName = dim->kind == ExprKind::kIdentifier
                                ? std::string(dim->text)
                                : ScopedTypeKey(dim);
  if (kName == "real" || kName == "shortreal" || kName == "realtime") {
    return true;
  }
  auto it = typedefs.find(kName);
  return it != typedefs.end() && ContainsRealType(it->second, typedefs);
}

void CheckRealAssocIndexTypes(const std::vector<Expr*>& dims, SourceLoc loc,
                              const TypedefMap& typedefs, DiagEngine& diag) {
  for (const Expr* dim : dims) {
    if (!IsRealIndexType(dim, typedefs)) continue;
    diag.Error(loc,
               "real or shortreal type shall not be used as an associative "
               "array index type",
               Subclause("7.8.5"));
    return;
  }
}

}  // namespace delta
