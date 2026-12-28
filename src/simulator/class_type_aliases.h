#pragma once

#include <string_view>

namespace delta {

class Arena;
class SimContext;
struct ClassTypeInfo;
struct RtlirDesign;

void RegisterClassTypeAliases(const RtlirDesign* design, SimContext& ctx,
                              Arena& arena);

void RegisterClassScopeTypedefAliases(ClassTypeInfo* info, SimContext& ctx,
                                      Arena& arena);

ClassTypeInfo* ClassNamed(std::string_view name, SimContext& ctx, Arena& arena);

}  // namespace delta
