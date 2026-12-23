#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <string_view>

#include "common/format_conversion.h"
#include "common/types.h"
#include "simulator/eval_format_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context_types.h"

namespace delta {

namespace {

template <typename... Values>
std::string Printed(const char* format, Values... values) {
  const int kLength = std::snprintf(nullptr, 0, format, values...);
  std::string text(static_cast<size_t>(kLength), '\0');
  std::snprintf(text.data(), text.size() + 1, format, values...);
  return text;
}

long double TimeValueOf(const Logic4Vec& val) {
  if (val.is_real) return RealVecToDouble(val);
  if (val.is_signed || val.width > 64)
    return std::strtold(FormatDecimalDigits(val).c_str(), nullptr);
  return static_cast<long double>(val.ToUint64());
}

}  // namespace

std::string FormatReal(const Logic4Vec& val, std::string_view specification) {
  return Printed(std::string(specification).c_str(), RealValueOf(val));
}

std::string FormatTime(const Logic4Vec& val, const FormatConversion& conversion,
                       const TimeFormatSpec& format, int value_order) {
  const long double kTime =
      TimeValueOf(val) * std::pow(10.0L, value_order - format.units_number);
  const size_t kWidth =
      conversion.has_width
          ? conversion.width
          : static_cast<size_t>(std::max(format.minimum_field_width, 0));
  return PaddedLeft(
      Printed("%.*Lf", format.precision_number, kTime) + format.suffix_string,
      kWidth, ' ');
}

std::string FormatRealAsInt(const Logic4Vec& val) {
  return Printed("%lld", static_cast<long long>(RealVecToDouble(val)));
}

}  // namespace delta
