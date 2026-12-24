#include "simulator/staged_packed_dims.h"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/variable.h"

namespace delta {

static uint64_t SpanOf(const PackedRange& dim) {
  return static_cast<uint64_t>(dim.HighIndex() - dim.LowIndex() + 1);
}

uint64_t PackedDimsSpan(const std::vector<PackedRange>& dims) {
  uint64_t span = 1;
  for (const PackedRange& dim : dims) span *= SpanOf(dim);
  return span;
}

static std::string TypeKey(std::string_view scope, std::string_view name) {
  std::string key(scope);
  key += "::";
  key += name;
  return key;
}

std::vector<std::pair<Expr*, Expr*>> PackedDimsWrittenOn(const DataType& type) {
  std::vector<std::pair<Expr*, Expr*>> dims = type.enum_array_dims;
  if (type.packed_dim_left != nullptr)
    dims.emplace_back(type.packed_dim_left, type.packed_dim_right);
  dims.insert(dims.end(), type.extra_packed_dims.begin(),
              type.extra_packed_dims.end());
  return dims;
}

static void AppendWrittenDims(const DataType& type, SimContext& ctx,
                              Arena& arena, std::vector<PackedRange>& dims) {
  auto bound = [&](const Expr* e) {
    return SelectBoundValue(EvalExpr(e, ctx, arena));
  };
  for (const auto& [kLeft, kRight] : PackedDimsWrittenOn(type))
    dims.push_back(PackedRange{.left = bound(kLeft), .right = bound(kRight)});
}

static void AppendDimsIn(std::string_view scope, const DataType& type,
                         SimContext& ctx, Arena& arena,
                         std::vector<PackedRange>& dims) {
  ctx.PushScope(scope);
  AppendWrittenDims(type, ctx, arena, dims);
  ctx.PopScope();
}

static const DataType* FindTypeIn(std::string_view& scope,
                                  std::string_view named_scope,
                                  std::string_view name,
                                  const SimContext& ctx) {
  if (!named_scope.empty()) scope = named_scope;
  if (!scope.empty()) {
    if (const DataType* found = ctx.FindTypeDeclaration(TypeKey(scope, name)))
      return found;
  } else if (const DataType* actual = ctx.FindTypeParamActual(name)) {
    return actual;
  }
  return ctx.FindTypeDeclaration(name);
}

StagedType StagedTypeBehind(const DataType& type, const SimContext& ctx) {
  StagedType behind{.type = &type, .scope = {}};
  while (behind.type != nullptr && behind.type->kind == DataTypeKind::kNamed &&
         behind.type->packed_dim_left == nullptr) {
    behind.type = FindTypeIn(behind.scope, behind.type->scope_name,
                             behind.type->type_name, ctx);
  }
  return behind;
}

void SignedPartFinder::Pass(const DataType& type) {
  last_ = &type;
  if (type.kind == DataTypeKind::kNamed && type.packed_dim_left != nullptr)
    selects_ += 1 + type.extra_packed_dims.size();
}

std::optional<size_t> SignedPartFinder::Found(const SimContext& ctx) const {
  if (selects_ == 0 || !last_->enum_array_dims.empty() ||
      !DeclaredTypeIsSigned(*last_, ctx))
    return std::nullopt;
  return selects_;
}

std::optional<size_t> SignedPartDepth(const DataType& type,
                                      std::string_view scope,
                                      const SimContext& ctx) {
  SignedPartFinder finder;
  const DataType* at = &type;
  while (at != nullptr) {
    finder.Pass(*at);
    if (at->kind != DataTypeKind::kNamed) break;
    at = FindTypeIn(scope, at->scope_name, at->type_name, ctx);
  }
  return finder.Found(ctx);
}

std::vector<PackedRange> NamedTypePackedDims(const NamedTypeRef& named,
                                             SimContext& ctx, Arena& arena) {
  std::vector<PackedRange> dims;
  std::string_view scope = named.outer_scope;
  const DataType* type = FindTypeIn(scope, named.scope, named.name, ctx);
  while (type != nullptr) {
    AppendDimsIn(scope, *type, ctx, arena, dims);
    if (type->kind != DataTypeKind::kNamed) break;
    type = FindTypeIn(scope, type->scope_name, type->type_name, ctx);
  }
  return dims;
}

std::vector<PackedRange> DeclaredTypePackedDims(const DataType& type,
                                                std::string_view scope,
                                                SimContext& ctx, Arena& arena) {
  std::vector<PackedRange> dims;
  AppendDimsIn(scope, type, ctx, arena, dims);
  if (type.kind != DataTypeKind::kNamed) return dims;
  std::vector<PackedRange> named = NamedTypePackedDims(
      {.scope = type.scope_name, .name = type.type_name, .outer_scope = scope},
      ctx, arena);
  dims.insert(dims.end(), named.begin(), named.end());
  return dims;
}

std::optional<PackedLevel> PackedDimsLevel(const std::vector<PackedRange>& dims,
                                           size_t depth) {
  if (depth >= dims.size()) return std::nullopt;
  PackedLevel level{.range = dims[depth], .elem_width = 1};
  for (size_t i = depth + 1; i < dims.size(); ++i)
    level.elem_width *= static_cast<uint32_t>(SpanOf(dims[i]));
  return level;
}

}  // namespace delta
