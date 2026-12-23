#pragma once

#include <cstddef>
#include <string_view>

namespace delta {

struct RealMathFunction {
  std::string_view name;
  size_t arguments;
  double (*value)(double first, double second);
};

const RealMathFunction* FindRealMathFunction(std::string_view name);

}  // namespace delta
