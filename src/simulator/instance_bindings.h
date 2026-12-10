#pragma once

#include <utility>
#include <vector>

#include "common/types.h"

namespace delta {

struct Expr;

struct InstanceBindings {
  std::vector<std::pair<const Expr*, Logic4Vec>> values;

  const Logic4Vec* Find(const Expr* site) const {
    for (const auto& [kBound, kValue] : values) {
      if (kBound == site) return &kValue;
    }
    return nullptr;
  }
};

}  // namespace delta
