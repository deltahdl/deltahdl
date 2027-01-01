#include "elaborator/elaborator_type_facts.h"

#include <algorithm>
#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "elaborator/const_eval.h"
#include "elaborator/net_data_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_typedef_facts.h"
#include "elaborator/type_eval.h"
#include "parser/ast_type.h"

namespace delta {

static std::optional<int64_t> BoundIn(const Expr* bound,
                                      const ScopeMap* scope) {
  return scope != nullptr ? ConstEvalInt(bound, *scope) : ConstEvalInt(bound);
}

static std::optional<PackedRange> TypeNameRange(const DataType& dtype,
                                                const TypedefMap& typedefs,
                                                const ScopeMap* scope) {
  if (dtype.kind == DataTypeKind::kNamed && dtype.packed_dim_left != nullptr)
    return std::nullopt;
  const DataType& end = LastTypeInChain(dtype, typedefs);
  if (end.kind == DataTypeKind::kNamed || end.packed_dim_left == nullptr ||
      end.packed_dim_right == nullptr || !end.extra_packed_dims.empty()) {
    return std::nullopt;
  }
  auto left = BoundIn(end.packed_dim_left, scope);
  auto right = BoundIn(end.packed_dim_right, scope);
  if (!left || !right) return std::nullopt;
  return PackedRange{*left, *right};
}

static uint32_t TypeNameWidth(const DataType& dtype, const TypedefMap& typedefs,
                              bool is_aggregate, const ScopeMap* scope) {
  if (is_aggregate || dtype.kind == DataTypeKind::kImplicit) return 0;
  return scope != nullptr ? EvalTypeWidth(dtype, typedefs, *scope)
                          : EvalTypeWidth(dtype, typedefs);
}

static RtlirTypeParamFacts NamedTypeFacts(std::string_view name,
                                          const DataType& dtype,
                                          const TypeNameSources& src,
                                          const ScopeMap* scope) {
  RtlirTypeParamFacts facts;
  facts.name = name;
  facts.width =
      TypeNameWidth(dtype, src.typedefs, src.aggregates.count(name) > 0, scope);
  facts.kind = ResolvedTypeKind(dtype, src.typedefs);
  facts.is_signed = IsSignedType(dtype, src.typedefs);
  facts.range = TypeNameRange(dtype, src.typedefs, scope);
  return facts;
}

static const DataType* StructureNamed(std::string_view name,
                                      const DataType& dtype,
                                      const TypeNameSources& src) {
  std::vector<std::string_view> names;
  const DataType* own = FollowTypedefs(dtype, src.typedefs, names);
  if (own == nullptr ||
      (own->kind != DataTypeKind::kStruct && own->kind != DataTypeKind::kUnion))
    return nullptr;
  if (names.empty()) return own;
  names.push_back(name);
  const bool kArray = std::ranges::any_of(names, [&](std::string_view link) {
    const DataType& type = src.typedefs.at(link);
    return src.aggregates.contains(link) ||
           (type.kind == DataTypeKind::kNamed &&
            type.packed_dim_left != nullptr);
  });
  return kArray ? nullptr : own;
}

void PopulateTypeWidths(const TypeNameSources& src, TypeNameFacts& out) {
  for (const auto& [kName, kDtype] : src.typedefs) {
    const RtlirTypeParamFacts kFacts =
        NamedTypeFacts(kName, kDtype, src, nullptr);
    out.widths[kName] = kFacts.width;
    out.kinds[kName] = kFacts.kind;
    out.is_signed[kName] = kFacts.is_signed;
    const DataType& end = LastTypeInChain(kDtype, src.typedefs);
    if (end.kind == DataTypeKind::kNamed && end.type_name != kName) {
      out.targets[kName] = end.type_name;
    }
    if (end.kind == DataTypeKind::kEnum) {
      out.enums[kName] = src.arena.Create<DataType>(end);
    }
    if (end.kind == DataTypeKind::kVirtualInterface) {
      out.interfaces[kName] = end.type_name;
    }
    if (kFacts.range) out.ranges[kName] = *kFacts.range;
    const DataType* own = StructureNamed(kName, kDtype, src);
    if (own == nullptr) continue;
    auto* copy = src.arena.Create<DataType>(*own);
    ResolveNestedAggregateTypes(*copy, src.typedefs, src.arena);
    out.layouts[kName] = copy;
  }
}

RtlirTypeParamFacts ParamTypeFacts(std::string_view name, const DataType& dtype,
                                   const TypeNameSources& src,
                                   const ScopeMap* scope) {
  RtlirTypeParamFacts facts = NamedTypeFacts(name, dtype, src, scope);
  facts.actual = src.arena.Create<DataType>(dtype);
  return facts;
}

void RecordTypeParamFacts(RtlirModule& mod,
                          const std::vector<std::string_view>& names,
                          const TypeNameSources& src, const ScopeMap& scope) {
  for (std::string_view name : names) {
    auto bound = src.typedefs.find(name);
    if (bound == src.typedefs.end()) continue;
    mod.type_param_facts.push_back(
        ParamTypeFacts(name, bound->second, src, &scope));
  }
}

}  // namespace delta
