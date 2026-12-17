#include "elaborator/class_parameter_flow.h"

#include <cstddef>
#include <set>
#include <vector>

#include "common/source_loc.h"

namespace delta {

void ClassParameterFlow::KeepBound(const ClassParameter& read,
                                   SourceLoc bound) {
  bounds_[read].push_back(bound);
}

void ClassParameterFlow::Pass(const ClassParameter& from,
                              const ClassParameter& into) {
  passes_[from].push_back(into);
}

std::vector<SourceLoc> ClassParameterFlow::BoundsReached(
    const ClassParameter& from) const {
  std::vector<SourceLoc> reached;
  std::vector<ClassParameter> order = {from};
  std::set<ClassParameter> seen = {from};
  for (std::size_t i = 0; i < order.size(); ++i) {
    const ClassParameter kAt = order[i];
    if (const auto kBounds = bounds_.find(kAt); kBounds != bounds_.end()) {
      reached.insert(reached.end(), kBounds->second.begin(),
                     kBounds->second.end());
    }
    const auto kNext = passes_.find(kAt);
    if (kNext == passes_.end()) continue;
    for (const ClassParameter& next : kNext->second) {
      if (seen.insert(next).second) order.push_back(next);
    }
  }
  return reached;
}

}  // namespace delta
