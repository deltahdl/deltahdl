#pragma once

#include <optional>
#include <vector>

#include "common/types.h"
#include "simulator/stream_members.h"

namespace delta {

struct Expr;
class SimContext;

StreamedKind StreamedKindOf(const Expr* expr, SimContext& ctx);

std::optional<std::vector<Logic4Vec>> AggregateValues(const Expr* elem,
                                                      SimContext& ctx);

std::vector<Logic4Vec> StreamedValues(const Expr* elem,
                                      const StreamedKind& kind,
                                      SimContext& ctx);

bool WithRangeLeavesArray(const Expr* elem, SimContext& ctx);

}  // namespace delta
