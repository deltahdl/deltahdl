#pragma once

#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "parser/ast_stmt.h"

namespace delta {

class Arena;
class SimContext;

std::vector<std::string_view> UnpackedElementNames(std::string_view name,
                                                   SimContext& ctx);

std::vector<std::string_view> WatchedNames(
    const std::unordered_set<std::string>& reads, SimContext& ctx);

std::vector<EventExpr> ImplicitListEvents(const Stmt* body,
                                          const std::vector<EventExpr>& sens,
                                          SimContext& ctx, Arena& arena);

std::vector<std::string_view> AlwaysCombWatchedNames(
    const Stmt* body, const std::vector<EventExpr>& sens, SimContext& ctx);

}  // namespace delta
