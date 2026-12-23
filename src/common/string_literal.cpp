#include "common/string_literal.h"

#include <charconv>
#include <cstddef>
#include <string>
#include <string_view>

namespace delta {

namespace {

std::string_view BetweenQuotes(std::string_view text) {
  const size_t kMarks = text.starts_with("\"\"\"") ? 3 : 1;
  return text.substr(kMarks, text.size() - (2 * kMarks));
}

size_t AppendCodedChar(std::string_view digits, int base, std::string& chars) {
  unsigned code = 0;
  const char* const kFirst = digits.data();
  const char* const kStop =
      std::from_chars(kFirst, kFirst + digits.size(), code, base).ptr;
  if (kStop != kFirst) chars += static_cast<char>(code);
  return static_cast<size_t>(kStop - kFirst);
}

size_t AppendEscape(std::string_view escape, std::string& chars) {
  static constexpr std::string_view kLetters = "ntvfa";
  static constexpr std::string_view kStandFor = "\n\t\v\f\a";
  if (escape.starts_with('\n')) return 1;
  if (escape.starts_with("\r\n")) return 2;
  if (const size_t kOctal = AppendCodedChar(escape.substr(0, 3), 8, chars);
      kOctal != 0)
    return kOctal;
  const char kEscaped = escape.front();
  if (kEscaped == 'x') {
    if (const size_t kHex = AppendCodedChar(escape.substr(1, 2), 16, chars);
        kHex != 0)
      return kHex + 1;
  }
  const size_t kLetter = kLetters.find(kEscaped);
  chars += kLetter == std::string_view::npos ? kEscaped : kStandFor[kLetter];
  return 1;
}

}  // namespace

std::string StringLiteralChars(std::string_view text) {
  std::string_view rest = BetweenQuotes(text);
  std::string chars;
  while (!rest.empty()) {
    size_t taken = 1;
    if (rest.front() == '\\' && rest.size() > 1) {
      taken += AppendEscape(rest.substr(1), chars);
    } else {
      chars += rest.front();
    }
    rest.remove_prefix(taken);
  }
  return chars;
}

}  // namespace delta
