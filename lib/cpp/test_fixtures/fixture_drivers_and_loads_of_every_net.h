#pragma once

#include <algorithm>
#include <vector>

#include "fixture_vpi_run.h"
#include "simulator/vpi_user.h"

namespace delta {

class DriversAndLoadsOfEveryNet : public VpiDesignRun {
 protected:
  static bool Holds(const std::vector<int>& kinds, int kind) {
    return std::ranges::find(kinds, kind) != kinds.end();
  }

  static std::vector<int> LinesOf(int relation, vpiHandle net, int kind) {
    std::vector<int> lines;
    for (vpiHandle obj : ObjectsOf(relation, net)) {
      if (vpi_get(vpiType, obj) == kind) {
        lines.push_back(vpi_get(vpiLineNo, obj));
      }
    }
    return lines;
  }

  static vpiHandle FirstOfKind(int relation, vpiHandle net, int kind) {
    for (vpiHandle obj : ObjectsOf(relation, net)) {
      if (vpi_get(vpiType, obj) == kind) return obj;
    }
    return nullptr;
  }
};

}  // namespace delta
