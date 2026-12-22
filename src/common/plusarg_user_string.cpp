#include "common/plusarg_user_string.h"

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <utility>

namespace delta {

namespace {

constexpr std::string_view kConversions = "dohxbefgsDOHXBEFGS";
constexpr std::string_view kOneFormat =
    "the user string of $value$plusargs must name exactly one format";
constexpr std::string_view kFormatLast =
    "the user string of $value$plusargs must end with its format";

PlusargUserString Faulty(std::string fault) {
  return {.plusarg = "", .conversion = '\0', .fault = std::move(fault)};
}

bool IsAConversion(std::string_view format) {
  const bool kPlain =
      format.size() == 2 || (format.size() == 3 && format[1] == '0');
  return kPlain && kConversions.find(format.back()) != std::string_view::npos;
}

}  // namespace

PlusargUserString ReadPlusargUserString(const std::string& text) {
  const size_t kPercent = text.find('%');
  if (kPercent == std::string::npos) return Faulty(std::string(kOneFormat));
  const size_t kLast = std::min(
      text.find_first_not_of("0123456789", kPercent + 1), text.size() - 1);
  const std::string kFormat = text.substr(kPercent, kLast - kPercent + 1);
  if (!IsAConversion(kFormat)) {
    return Faulty(
        std::format("$value$plusargs: {} is not one of the conversions a user "
                    "string may name",
                    kFormat));
  }
  const std::string kRest = text.substr(kLast + 1);
  if (kRest.find('%') != std::string::npos)
    return Faulty(std::string(kOneFormat));
  if (!kRest.empty()) return Faulty(std::string(kFormatLast));
  return {.plusarg = text.substr(0, kPercent),
          .conversion = static_cast<char>(
              std::tolower(static_cast<unsigned char>(kFormat.back()))),
          .fault = ""};
}

}  // namespace delta
