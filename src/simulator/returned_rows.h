#pragma once

#include <vector>

#include "common/types.h"

namespace delta {

class Arena;
struct ReturnedAggregate;

std::vector<Logic4Vec> ElementsOfRow(const ReturnedAggregate& returned,
                                     const Logic4Vec& index, Arena& arena);

}  // namespace delta
