#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct QueryDims {
  std::vector<RtlirUnpackedDim> dims;
  size_t unpacked = 0;
  bool has_packed = true;
};

using RangeExprs = std::vector<std::pair<const Expr*, const Expr*>>;

std::optional<std::vector<RtlirUnpackedDim>> FoldRanges(
    const RangeExprs& ranges, const ScopeMap& scope) {
  std::vector<RtlirUnpackedDim> dims;
  for (const auto& [kLeft, kRight] : ranges) {
    auto lv = ConstEvalInt(kLeft, scope);
    auto rv = ConstEvalInt(kRight, scope);
    if (!lv || !rv) return std::nullopt;
    dims.push_back(RtlirUnpackedDim{*lv, *rv});
  }
  return dims;
}

std::optional<RtlirUnpackedDim> KeywordDim(std::string_view kw) {
  if (kw == "byte") return RtlirUnpackedDim{7, 0};
  if (kw == "shortint") return RtlirUnpackedDim{15, 0};
  if (kw == "int" || kw == "integer") return RtlirUnpackedDim{31, 0};
  if (kw == "longint" || kw == "time") return RtlirUnpackedDim{63, 0};
  return std::nullopt;
}

bool IsIntegralKind(DataTypeKind kind) {
  static constexpr DataTypeKind kIntegral[] = {
      DataTypeKind::kLogic,   DataTypeKind::kReg,      DataTypeKind::kBit,
      DataTypeKind::kByte,    DataTypeKind::kShortint, DataTypeKind::kInt,
      DataTypeKind::kLongint, DataTypeKind::kInteger,  DataTypeKind::kTime};
  return std::ranges::find(kIntegral, kind) != std::end(kIntegral);
}

RangeExprs WrittenRanges(const DataType& type) {
  RangeExprs ranges;
  if (type.packed_dim_left != nullptr && type.packed_dim_right != nullptr) {
    ranges.emplace_back(type.packed_dim_left, type.packed_dim_right);
  }
  ranges.insert(ranges.end(), type.extra_packed_dims.begin(),
                type.extra_packed_dims.end());
  return ranges;
}

std::optional<std::vector<RtlirUnpackedDim>> DataTypeDims(
    const DataType& written, const ScopeMap& scope) {
  const std::vector<const DataType*> kChain =
      ChainOfTypes(written, [](const DataType& named) {
        return WrittenRanges(named).empty() ? RegisteredTypedef(named.type_name)
                                            : nullptr;
      });
  const DataType& type = *kChain.back();
  const RangeExprs kRanges = WrittenRanges(type);
  if (!kRanges.empty()) return FoldRanges(kRanges, scope);
  bool packed_aggregate =
      type.is_packed &&
      (type.kind == DataTypeKind::kStruct || type.kind == DataTypeKind::kUnion);
  if (!IsIntegralKind(type.kind) && !packed_aggregate) return std::nullopt;
  int64_t width = RegisteredTypeWidth(type, scope);
  return std::vector<RtlirUnpackedDim>{RtlirUnpackedDim{width - 1, 0}};
}

std::optional<RangeExprs> KeywordRanges(const Expr* arg) {
  if (arg->kind == ExprKind::kIdentifier) {
    bool vector =
        arg->text == "bit" || arg->text == "logic" || arg->text == "reg";
    return vector ? std::optional<RangeExprs>(RangeExprs{}) : std::nullopt;
  }
  if (arg->kind != ExprKind::kSelect || arg->base == nullptr ||
      arg->index_end == nullptr || arg->is_part_select_plus ||
      arg->is_part_select_minus) {
    return std::nullopt;
  }
  auto ranges = KeywordRanges(arg->base);
  if (ranges) ranges->emplace_back(arg->index, arg->index_end);
  return ranges;
}

std::optional<QueryDims> TypeQueryDims(
    std::optional<std::vector<RtlirUnpackedDim>> dims) {
  if (!dims) return std::nullopt;
  return QueryDims{*std::move(dims), 0, true};
}

std::optional<std::vector<RtlirUnpackedDim>> ParamPackedDims(
    const RtlirParamDecl& param, const ScopeMap& scope) {
  if (param.is_real_value || param.is_string_value || param.is_type_param) {
    return std::nullopt;
  }
  if (param.decl_type != nullptr && !param.decl_type_implicit) {
    return DataTypeDims(*param.decl_type, scope);
  }
  int64_t width = ParamStorageShapeOf(param).width;
  return std::vector<RtlirUnpackedDim>{RtlirUnpackedDim{width - 1, 0}};
}

std::optional<QueryDims> ParamDims(const RtlirParamDecl& param) {
  const DeclaringBlockFrame kFrame(param.gen_block_prefix);
  const ScopeMap kScope = RegisteredConstants();
  QueryDims out;
  if (param.unpacked_dims != nullptr) {
    for (const Expr* dim : *param.unpacked_dims) {
      auto folded = FoldUnpackedDimBounds(dim, kScope);
      if (!folded) return std::nullopt;
      out.dims.push_back(*folded);
    }
  }
  out.unpacked = out.dims.size();
  auto packed = ParamPackedDims(param, kScope);
  out.has_packed = packed.has_value();
  if (packed) out.dims.insert(out.dims.end(), packed->begin(), packed->end());
  return out;
}

std::optional<QueryDims> VariableDims(const RtlirVariable& var) {
  if (var.num_unpacked_dims == 0 ||
      var.unpacked_dims.size() != var.num_unpacked_dims)
    return std::nullopt;
  return QueryDims{var.unpacked_dims, var.unpacked_dims.size(), false};
}

std::optional<QueryDims> DeclaredDims(const NearestDeclaration& named) {
  if (named.loop_index != nullptr)
    return QueryDims{{RtlirUnpackedDim{31, 0}}, 0, true};
  if (named.param != nullptr) return ParamDims(*named.param);
  if (named.variable != nullptr) return VariableDims(*named.variable);
  return std::nullopt;
}

std::optional<QueryDims> QueryDimsOf(const Expr* arg, const ScopeMap& scope) {
  if (arg->kind == ExprKind::kTypeRef && arg->type_value != nullptr) {
    return TypeQueryDims(DataTypeDims(*arg->type_value, scope));
  }
  if (auto ranges = KeywordRanges(arg)) {
    if (ranges->empty()) return QueryDims{{RtlirUnpackedDim{0, 0}}, 0, true};
    return TypeQueryDims(FoldRanges(*ranges, scope));
  }
  if (arg->kind != ExprKind::kIdentifier) return std::nullopt;
  if (auto dim = KeywordDim(arg->text)) return QueryDims{{*dim}, 0, true};
  const NearestDeclaration kNamed = RegisteredDeclarationNamed(arg->text);
  if (NamesAValue(kNamed)) return DeclaredDims(kNamed);
  const DataType* type = RegisteredTypedef(arg->text);
  if (type == nullptr) return std::nullopt;
  return TypeQueryDims(DataTypeDims(*type, scope));
}

int64_t DimensionAnswer(std::string_view callee, const RtlirUnpackedDim& dim) {
  if (callee == "$left") return dim.left;
  if (callee == "$right") return dim.right;
  if (callee == "$low") return dim.Low();
  if (callee == "$high") return dim.left > dim.right ? dim.left : dim.right;
  if (callee == "$increment") return dim.left >= dim.right ? 1 : -1;
  return dim.Size();
}

}  // namespace

std::optional<RtlirUnpackedDim> FoldUnpackedDimBounds(const Expr* dim,
                                                      const ScopeMap& scope) {
  if (dim == nullptr) return std::nullopt;
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon) {
    auto lv = ConstEvalInt(dim->lhs, scope);
    auto rv = ConstEvalInt(dim->rhs, scope);
    if (!lv || !rv) return std::nullopt;
    return RtlirUnpackedDim{*lv, *rv};
  }
  auto sv = ConstEvalInt(dim, scope);
  if (!sv || *sv <= 0) return std::nullopt;
  return RtlirUnpackedDim{0, *sv - 1};
}

static bool IsOpenDim(const Expr* dim) {
  return dim == nullptr || (dim->kind == ExprKind::kIdentifier &&
                            (dim->text == "$" || dim->text == "*"));
}

static bool IsFixedDim(const Expr* dim, const ScopeMap& scope) {
  if (IsOpenDim(dim)) return false;
  return !IndexDimType(dim).has_value() ||
         FoldUnpackedDimBounds(dim, scope).has_value();
}

static bool IsDynamicallySizedParam(const RtlirParamDecl& param) {
  if (param.unpacked_dims == nullptr) {
    return param.decl_type != nullptr &&
           IsStringType(*param.decl_type, RegisteredTypedefsOrNone());
  }
  if (param.unpacked_bounds.size() == param.unpacked_dims->size()) return false;
  const DeclaringBlockFrame kFrame(param.gen_block_prefix);
  const ScopeMap kScope = RegisteredConstants();
  return !std::ranges::all_of(*param.unpacked_dims, [&kScope](const Expr* dim) {
    return IsFixedDim(dim, kScope);
  });
}

bool IsDynamicallySized(const Expr* arg) {
  if (arg->kind != ExprKind::kIdentifier) return false;
  const NearestDeclaration kNamed = RegisteredDeclarationNamed(arg->text);
  if (kNamed.param != nullptr) return IsDynamicallySizedParam(*kNamed.param);
  const RtlirVariable* var = kNamed.variable;
  return var != nullptr &&
         (var->is_dynamic || var->is_queue || var->is_assoc || var->is_string);
}

bool IsArrayQueryFunction(std::string_view name) {
  return name == "$dimensions" || name == "$unpacked_dimensions" ||
         name == "$left" || name == "$right" || name == "$low" ||
         name == "$high" || name == "$increment" || name == "$size";
}

std::optional<int64_t> EvalConstArrayQuery(const Expr* expr,
                                           const ScopeMap& scope) {
  if (expr->args.empty() || expr->args[0] == nullptr) return std::nullopt;
  auto dims = QueryDimsOf(expr->args[0], scope);
  if (!dims) return std::nullopt;
  if (expr->callee == "$dimensions") {
    if (!dims->has_packed) return std::nullopt;
    return static_cast<int64_t>(dims->dims.size());
  }
  if (expr->callee == "$unpacked_dimensions") {
    return static_cast<int64_t>(dims->unpacked);
  }
  std::optional<int64_t> n =
      expr->args.size() >= 2 ? ConstEvalInt(expr->args[1], scope) : 1;
  if (!n || *n < 1 || static_cast<size_t>(*n) > dims->dims.size()) {
    return std::nullopt;
  }
  return DimensionAnswer(expr->callee, dims->dims[static_cast<size_t>(*n - 1)]);
}

}  // namespace delta
