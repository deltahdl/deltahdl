#pragma once

#include <cstdint>
#include <optional>
#include <span>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "simulator/sim_context_types.h"

namespace delta {

class Arena;
class SimContext;
struct DataType;
struct Expr;
struct PatternKeySubject;
struct StructFieldInfo;
struct StructTypeInfo;

struct SubarrayType {
  std::span<const FixedDimShape> dims;
  const PatternKeySubject* leaf;
  uint32_t leaf_width;
  const StructTypeInfo* layout;
};

struct SubarrayFallback {
  Expr* value;
  bool spread;
  uint32_t leaf_width;
  bool cast_done;
  std::optional<Logic4Vec> cast;
  const StructTypeInfo* layout;
};

std::optional<FixedDimShape> FixedDimOf(const Expr* dim, SimContext& ctx,
                                        Arena& arena);

std::vector<FixedDimShape> ArrayInfoDims(const ArrayInfo& info);

bool NamesUnpackedArrayTypedef(std::string_view name, const SimContext& ctx);

struct ArrayTypedefType {
  std::vector<const Expr*> dims = {};
  const DataType* element = nullptr;
};

ArrayTypedefType ArrayTypedefTypeOf(std::string_view name,
                                    const SimContext& ctx);

bool ArrayTypeMatchesField(std::string_view key, const StructFieldInfo& field,
                           SimContext& ctx, Arena& arena);

SubarrayFallback FallbackFor(const Expr* pattern, const SubarrayType& sub,
                             SimContext& ctx, Arena& arena);

const std::optional<Logic4Vec>& LeafCastOf(SubarrayFallback& fallback,
                                           SimContext& ctx, Arena& arena);

std::optional<Logic4Vec> CastArrayToLeaf(const Expr* value, uint32_t leaf_width,
                                         SimContext& ctx, Arena& arena);

}  // namespace delta
