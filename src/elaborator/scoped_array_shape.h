#pragma once

#include <cstddef>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/elaborator_call_targets_internal.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/type_site_lookup.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/value_kind.h"

namespace delta {

struct ClassDecl;
struct DataType;
struct Expr;

struct SitedDim {
  const Expr* dim = nullptr;
  TypeSite site = {};
  const ClassDecl* owner = nullptr;
};

struct ScopedShape {
  std::vector<SitedDim> dims;
  SitedType element = {};
  std::shared_ptr<const DataType> kept = nullptr;
  const ClassDecl* owner = nullptr;
  std::string named;
  bool random = false;
  bool sliced = false;
  bool open = false;
  bool dims_written = false;
};

struct ScopedIterator {
  std::string_view name;
  const ScopedShape* visited = nullptr;
  const ScopedIterator* outer = nullptr;
  std::string_view index_method = "index";
};

std::string_view NameGiven(const Expr& call, std::size_t at,
                           std::string_view by_default);

const ScopedIterator* IteratorIndexed(const Expr& access,
                                      const ScopedIterator& iterator);

std::optional<ScopedShape> ShapeInScope(const Expr& e, const DataScope& scope,
                                        const ScopedIterator& iterator);

UnpackedKind DimKindInScope(const SitedDim& dim, const DataScope& scope);

ValueKind IndexKindInScope(const ScopedShape& shape, const DataScope& scope);

bool TakesIndexInScope(const ScopedShape& array, const ScopedShape& argument,
                       const DataScope& scope);

ValueKind ElementKindInScope(const ScopedShape& shape, const DataScope& scope);

ValueKind ValueKindInScope(const Expr& e, const DataScope& scope,
                           const ScopedIterator& iterator);

}  // namespace delta
