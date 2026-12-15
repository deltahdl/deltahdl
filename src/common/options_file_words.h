#pragma once

#include <string>
#include <vector>

namespace delta {

struct OptionsFileWord {
  std::string text;
  int line = 0;
};

std::vector<OptionsFileWord> OptionsFileWords(const std::string& text);

}  // namespace delta
