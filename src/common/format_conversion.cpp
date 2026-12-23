#include "common/format_conversion.h"

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <cstdlib>
#include <string>
#include <string_view>
#include <vector>

namespace delta {

namespace {

constexpr std::string_view kDecimalDigits = "0123456789";
constexpr std::string_view kSignAndShapeFlags = "-+ #";
constexpr std::string_view kFlags = "-+ #0";
constexpr std::string_view kLettersOfOtherFormats = "hxdobclvmpstuz";

size_t EndOfRun(std::string_view fmt, std::string_view characters,
                size_t from) {
  return std::min(fmt.find_first_not_of(characters, from), fmt.size());
}

bool HoldsOneOf(std::string_view text, std::string_view characters) {
  return text.find_first_of(characters) != std::string_view::npos;
}

FormatConversion ReadConversion(std::string_view fmt, size_t at) {
  const size_t kFlagsEnd = EndOfRun(fmt, kFlags, at + 1);
  const size_t kWidthEnd = EndOfRun(fmt, kDecimalDigits, kFlagsEnd);
  const std::string_view kSize = fmt.substr(at + 1, kWidthEnd - at - 1);
  const std::string kWidth(fmt.substr(kFlagsEnd, kWidthEnd - kFlagsEnd));
  const bool kHasPrecision = fmt.substr(kWidthEnd).starts_with('.');
  const size_t kLetterAt =
      kHasPrecision ? EndOfRun(fmt, kDecimalDigits, kWidthEnd + 1) : kWidthEnd;
  const std::string_view kLetter = fmt.substr(kLetterAt, 1);
  FormatConversion conversion;
  conversion.text = fmt.substr(at, kLetterAt + kLetter.size() - at);
  conversion.offset = at;
  if (!kLetter.empty()) {
    conversion.letter = static_cast<char>(
        std::tolower(static_cast<unsigned char>(kLetter.front())));
  }
  conversion.has_width = HoldsOneOf(kSize, kDecimalDigits);
  conversion.width = std::strtoull(kWidth.c_str(), nullptr, 10);
  conversion.only_real = kHasPrecision || HoldsOneOf(kSize, kSignAndShapeFlags);
  return conversion;
}

}  // namespace

bool FormatConversion::IsReal() const {
  return letter == 'e' || letter == 'f' || letter == 'g';
}

bool FormatConversion::IsDefined() const {
  if (IsReal()) return true;
  if (letter == '%') return text == "%%";
  return !only_real &&
         kLettersOfOtherFormats.find(letter) != std::string_view::npos;
}

bool FormatConversion::TakesArgument() const {
  return letter != 'm' && letter != 'l' && text != "%%";
}

std::vector<FormatConversion> FormatConversions(std::string_view fmt) {
  std::vector<FormatConversion> conversions;
  size_t at = fmt.find('%');
  while (at != std::string_view::npos) {
    conversions.push_back(ReadConversion(fmt, at));
    at = fmt.find('%', at + conversions.back().text.size());
  }
  return conversions;
}

size_t CountFormatConversions(std::string_view fmt) {
  const std::vector<FormatConversion> kConversions = FormatConversions(fmt);
  return static_cast<size_t>(
      std::ranges::count_if(kConversions, &FormatConversion::TakesArgument));
}

std::string RenderFormat(std::string_view fmt, const ConversionText& text_of) {
  std::string out;
  size_t copied = 0;
  for (const FormatConversion& conversion : FormatConversions(fmt)) {
    out += fmt.substr(copied, conversion.offset - copied);
    copied = conversion.offset + conversion.text.size();
    out += conversion.text == "%%" ? "%" : text_of(conversion);
  }
  out += fmt.substr(copied);
  return out;
}

}  // namespace delta
