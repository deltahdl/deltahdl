#pragma once

#include <string>

namespace delta {

struct ModuleItem;

struct OuterPart {
  const ModuleItem* variable = nullptr;
  std::string element = {};
};

}  // namespace delta
