#pragma once

#include <cstdint>
#include <string_view>

namespace delta {

class Arena;
class SimContext;
struct ClassTypeInfo;
struct RtlirDesign;

enum class TypedefPlace : uint8_t { kAnywhere, kOutsideTheTop, kInTheTop };

void RegisterClassTypeAliases(const RtlirDesign* design, TypedefPlace place,
                              SimContext& ctx, Arena& arena);

void RegisterNestedClassAliases(const ClassTypeInfo& outer, SimContext& ctx,
                                Arena& arena);

void RegisterClassScopeTypedefAliases(ClassTypeInfo* info, SimContext& ctx,
                                      Arena& arena);

ClassTypeInfo* ClassNamed(std::string_view name, SimContext& ctx, Arena& arena);

}  // namespace delta
