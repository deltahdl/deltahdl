#pragma once

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>

#include "common/source_loc.h"

namespace delta {

class Arena;
struct Expr;
class SimContext;
struct StructTypeInfo;

struct UnionTagMismatch {
  std::string union_name;
  std::string member;
  std::string tag;
  uint32_t holder_width = 0;
};

const StructTypeInfo* PropertyAggregateLayout(std::string_view name,
                                              SimContext& ctx,
                                              std::string& key);

const StructTypeInfo* ResolveMemberLayout(std::string_view base_name,
                                          const StructTypeInfo* info,
                                          std::string_view field_name,
                                          SimContext& ctx);

std::optional<UnionTagMismatch> FindUnionTagMismatch(
    std::string_view base_name, const StructTypeInfo* info,
    std::string_view field_name, SimContext& ctx);

std::optional<UnionTagMismatch> FindPropertyTagMismatch(std::string_view name,
                                                        SimContext& ctx);

void ReportReadAgainstTag(const UnionTagMismatch& mismatch, SourceLoc loc,
                          SimContext& ctx);

void ReportWriteAgainstTag(const UnionTagMismatch& mismatch, SourceLoc loc,
                           SimContext& ctx);

bool ArrayIsReadAgainstTag(const Expr* member, SimContext& ctx, Arena& arena);

}  // namespace delta
