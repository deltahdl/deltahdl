#pragma once

#include <cstddef>
#include <string>
#include <vector>

namespace delta {

struct WrittenElement {
  std::string text;
  bool excludes_others = false;
};

struct ElementPair {
  std::size_t first = 0;
  std::size_t second = 0;

  auto operator<=>(const ElementPair&) const = default;
};

std::vector<ElementPair> OverlappingElements(
    const std::vector<WrittenElement>& elements);

}  // namespace delta
