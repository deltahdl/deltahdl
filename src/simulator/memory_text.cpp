#include "simulator/memory_text.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "simulator/memory_selection.h"
#include "simulator/sim_context.h"

namespace delta {

namespace {

constexpr std::string_view kSpaces = " \t\n\r\f\v";
constexpr std::string_view kAddressCharacters = "0123456789abcdefABCDEF";
constexpr std::string_view kHexCharacters = "0123456789abcdefABCDEFxXzZ?_";
constexpr std::string_view kBinaryCharacters = "01xXzZ?_";
constexpr std::string_view kPaddingDigits = "xXzZ?";
constexpr size_t kCommentOpening = 2;

void SkipComment(std::string_view& text, std::string_view closing) {
  const size_t kAt = text.find(closing, kCommentOpening);
  text.remove_prefix(kAt == std::string_view::npos ? text.size()
                                                   : kAt + closing.size());
}

void SkipGaps(std::string_view& text) {
  size_t before = 0;
  do {
    before = text.size();
    text.remove_prefix(std::min(text.find_first_not_of(kSpaces), text.size()));
    if (text.starts_with("//")) SkipComment(text, "\n");
    if (text.starts_with("/*")) SkipComment(text, "*/");
  } while (text.size() != before);
}

size_t TokenLength(std::string_view text) {
  const std::string_view kWord = text.substr(0, text.find_first_of(kSpaces));
  return std::min({kWord.find("//"), kWord.find("/*"), kWord.size()});
}

bool Spells(std::string_view digits, std::string_view allowed) {
  return !digits.empty() && !digits.starts_with('_') &&
         digits.find_first_not_of(allowed) == std::string_view::npos;
}

Logic4Word BitsOfDigit(char digit, uint64_t ones) {
  if (digit == 'x' || digit == 'X') return {.aval = ones, .bval = ones};
  if (digit == 'z' || digit == 'Z' || digit == '?')
    return {.aval = 0, .bval = ones};
  const uint64_t kCode = static_cast<unsigned char>(digit);
  const uint64_t kLetter = (kCode | 0x20U) - 'a' + 10U;
  return {.aval = kCode <= '9' ? kCode - '0' : kLetter, .bval = 0};
}

}  // namespace

void MemoryTextScanner::Advance() {
  SkipGaps(rest_);
  if (rest_.empty()) {
    kind_ = MemoryToken::kEnd;
    return;
  }
  const std::string_view kToken = rest_.substr(0, TokenLength(rest_));
  rest_.remove_prefix(kToken.size());
  if (kToken.starts_with('@')) {
    kind_ = MemoryToken::kAddress;
    digits_ = kToken.substr(1);
    if (Spells(digits_, kAddressCharacters)) return;
  } else {
    kind_ = MemoryToken::kNumber;
    digits_ = kToken;
    if (Spells(digits_, task_.is_hex ? kHexCharacters : kBinaryCharacters))
      return;
  }
  ReportToken(kToken);
  kind_ = MemoryToken::kFault;
}

void MemoryTextScanner::ReportToken(std::string_view token) const {
  const std::string kFault =
      kind_ == MemoryToken::kAddress
          ? std::string(
                ": '@' is not followed directly by a hexadecimal address")
          : std::format(" is not an unsized {} number",
                        task_.is_hex ? "hexadecimal" : "binary");
  task_.ctx.GetDiag().Error(
      task_.loc, std::format("{}: '{}'{}", task_.name, token, kFault),
      Subclause("21.4"));
}

Logic4Vec ParseMemoryNumber(Arena& arena, std::string_view digits, bool is_hex,
                            uint32_t least_width) {
  const uint32_t kDigitBits = is_hex ? 4 : 1;
  const uint64_t kOnes = is_hex ? 0xF : 1;
  std::string written(digits);
  std::erase(written, '_');
  const size_t kDigits = std::max<size_t>(
      written.size(), (least_width + kDigitBits - 1) / kDigitBits);
  const char kPadding =
      kPaddingDigits.contains(written.front()) ? written.front() : '0';
  written.insert(0, kDigits - written.size(), kPadding);
  Logic4Vec number =
      MakeLogic4Vec(arena, static_cast<uint32_t>(kDigits) * kDigitBits);
  for (size_t at = 0; at < kDigits; ++at) {
    const Logic4Word kBits = BitsOfDigit(written[kDigits - 1 - at], kOnes);
    const size_t kBit = at * kDigitBits;
    Logic4Word& word = number.words[kBit / 64];
    word.aval |= kBits.aval << (kBit % 64);
    word.bval |= kBits.bval << (kBit % 64);
  }
  return number;
}

}  // namespace delta
