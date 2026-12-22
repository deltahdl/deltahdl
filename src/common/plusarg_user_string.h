#pragma once

#include <string>

namespace delta {

struct PlusargUserString {
  std::string plusarg;
  char conversion;
  std::string fault;
};

PlusargUserString ReadPlusargUserString(const std::string& text);

}  // namespace delta
