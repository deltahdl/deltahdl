#include "common/real_math_functions.h"

#include <algorithm>
#include <cmath>
#include <iterator>
#include <string_view>

namespace delta {

namespace {

constexpr RealMathFunction kRealMathFunctions[] = {
    {"$ln", 1, [](double x, double) { return std::log(x); }},
    {"$log10", 1, [](double x, double) { return std::log10(x); }},
    {"$exp", 1, [](double x, double) { return std::exp(x); }},
    {"$sqrt", 1, [](double x, double) { return std::sqrt(x); }},
    {"$pow", 2, [](double x, double y) { return std::pow(x, y); }},
    {"$floor", 1, [](double x, double) { return std::floor(x); }},
    {"$ceil", 1, [](double x, double) { return std::ceil(x); }},
    {"$sin", 1, [](double x, double) { return std::sin(x); }},
    {"$cos", 1, [](double x, double) { return std::cos(x); }},
    {"$tan", 1, [](double x, double) { return std::tan(x); }},
    {"$asin", 1, [](double x, double) { return std::asin(x); }},
    {"$acos", 1, [](double x, double) { return std::acos(x); }},
    {"$atan", 1, [](double x, double) { return std::atan(x); }},
    {"$atan2", 2, [](double y, double x) { return std::atan2(y, x); }},
    {"$hypot", 2, [](double x, double y) { return std::hypot(x, y); }},
    {"$sinh", 1, [](double x, double) { return std::sinh(x); }},
    {"$cosh", 1, [](double x, double) { return std::cosh(x); }},
    {"$tanh", 1, [](double x, double) { return std::tanh(x); }},
    {"$asinh", 1, [](double x, double) { return std::asinh(x); }},
    {"$acosh", 1, [](double x, double) { return std::acosh(x); }},
    {"$atanh", 1, [](double x, double) { return std::atanh(x); }},
};

}  // namespace

const RealMathFunction* FindRealMathFunction(std::string_view name) {
  const auto* found =
      std::ranges::find(kRealMathFunctions, name, &RealMathFunction::name);
  return found == std::end(kRealMathFunctions) ? nullptr : found;
}

}  // namespace delta
