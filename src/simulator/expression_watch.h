#pragma once

#include <functional>

namespace delta {

struct Expr;
class SimContext;
struct Variable;

void WatchReadsOf(const Expr* expr, const Variable* besides, SimContext& ctx,
                  const std::function<bool()>& changed);

}  // namespace delta
