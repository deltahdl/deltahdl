#pragma once

#include <cstdint>
#include <optional>
#include <string_view>

namespace delta {

class Arena;
struct ClassTypeInfo;
struct DataType;
struct Expr;
class SimContext;

uint32_t ScopedTypeParamWidth(std::string_view name, SimContext& ctx);

std::optional<bool> RunningClassTypeRefsMatch(const Expr* a, const Expr* b,
                                              SimContext& ctx);

uint32_t SpecializationTypeParamWidth(const Expr* scope, SimContext& ctx,
                                      Arena& arena);

}  // namespace delta
