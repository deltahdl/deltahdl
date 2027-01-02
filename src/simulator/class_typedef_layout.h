#pragma once

#include <cstdint>
#include <string_view>

#include "elaborator/const_eval.h"

namespace delta {

struct ClassDecl;
struct ClassMember;
struct ClassTypeInfo;
struct DataType;
struct StructTypeInfo;
class SimContext;

void RecordMembersSeenFrom(const DataType& type, const ClassTypeInfo& declarer,
                           SimContext& ctx);

bool ClassHasValueParams(const ClassDecl& decl);

const DataType* ClassAggregateTypedef(const ClassDecl& decl,
                                      std::string_view name);

std::string_view RegisterSpecializationTypedefLayout(
    std::string_view spelled, const ClassTypeInfo& declarer,
    std::string_view name, const ScopeMap& scope, SimContext& ctx);

std::string_view RegisterSpecializationInPlaceLayout(
    std::string_view spelled, const ClassTypeInfo& declarer,
    const ClassMember& member, const ScopeMap& scope, SimContext& ctx);

const ClassTypeInfo* ClassTypedefDeclarer(std::string_view name,
                                          const ClassTypeInfo& info,
                                          const ClassDecl& cls,
                                          const ClassDecl*& decl);

std::string_view ClassTypedefLayoutKey(const ClassTypeInfo& cls,
                                       std::string_view name, SimContext& ctx);

std::string_view InPlaceAggregateLayoutKey(std::string_view scope,
                                           std::string_view name,
                                           const DataType& type,
                                           SimContext& ctx);

const StructTypeInfo* MethodClassTypedefLayout(std::string_view name,
                                               SimContext& ctx,
                                               std::string_view* key);

struct PropertyKeyScope {
  const ClassTypeInfo& info;
  const ClassDecl& cls;
  const ScopeMap& params;
};

struct PropertyLayout {
  std::string_view key;
  uint32_t count = 1;
};

uint32_t ElementsWrittenOn(const DataType& type, const ScopeMap& params,
                           SimContext& ctx);

PropertyLayout LayoutOfProperty(const DataType& type,
                                const PropertyKeyScope& place, SimContext& ctx);

PropertyLayout LayoutOfTypeArgument(const DataType& type,
                                    const PropertyKeyScope& place,
                                    SimContext& ctx);

std::string_view ActualLayoutKey(const ClassTypeInfo& spec,
                                 std::string_view param, const DataType& actual,
                                 const ScopeMap& scope, SimContext& ctx);

}  // namespace delta
