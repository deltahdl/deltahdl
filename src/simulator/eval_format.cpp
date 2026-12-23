#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "common/format_conversion.h"
#include "common/types.h"
#include "simulator/eval_format_internal.h"
#include "simulator/evaluation.h"
#include "simulator/net.h"

namespace delta {

std::string FormatValueAsString(const Logic4Vec& val) {
  std::string result;
  uint32_t nbytes = (val.width + 7) / 8;
  for (uint32_t i = nbytes; i > 0; --i) {
    uint32_t byte_offset = (i - 1) * 8;
    uint64_t aval = val.words[byte_offset / 64].aval;
    auto ch = static_cast<char>((aval >> (byte_offset % 64)) & 0xFFU);
    if (ch == 0 && result.empty()) continue;
    result += ch;
  }
  return result;
}

std::string PaddedLeft(const std::string& text, size_t width, char pad) {
  if (text.size() >= width) return text;
  return std::string(width - text.size(), pad) + text;
}

enum class XZClass : std::uint8_t { kKnown, kAllX, kAllZ, kSomeX, kSomeZ };

static void ReadBit(const Logic4Vec& val, uint32_t i, bool& a, bool& b) {
  uint32_t w = i / 64;
  uint64_t mask = uint64_t{1} << (i % 64);
  a = (val.words[w].aval & mask) != 0;
  b = (val.words[w].bval & mask) != 0;
}

static XZClass ClassifyBits(const Logic4Vec& val, uint32_t lo, uint32_t hi) {
  bool has_known = false, has_x = false, has_z = false;
  for (uint32_t i = lo; i < hi; ++i) {
    bool a = false, b = false;
    ReadBit(val, i, a, b);
    if (!b)
      has_known = true;
    else if (a)
      has_x = true;
    else
      has_z = true;
  }
  if (!has_x && !has_z) return XZClass::kKnown;
  if (has_x && !has_z && !has_known) return XZClass::kAllX;
  if (has_z && !has_x && !has_known) return XZClass::kAllZ;
  return has_x ? XZClass::kSomeX : XZClass::kSomeZ;
}

static char XZDigitChar(XZClass c) {
  switch (c) {
    case XZClass::kAllX:
      return 'x';
    case XZClass::kAllZ:
      return 'z';
    case XZClass::kSomeX:
      return 'X';
    case XZClass::kSomeZ:
      return 'Z';
    default:
      return 0;
  }
}

static std::string FormatRadixXZ(const Logic4Vec& val, uint32_t group_size) {
  uint32_t ndigits = (val.width + group_size - 1) / group_size;
  std::string out;
  out.reserve(ndigits);
  for (uint32_t d = ndigits; d > 0; --d) {
    uint32_t lo = (d - 1) * group_size;
    uint32_t hi = lo + group_size;
    if (hi > val.width) hi = val.width;
    char xz = XZDigitChar(ClassifyBits(val, lo, hi));
    if (xz != 0) {
      out += xz;
      continue;
    }
    uint32_t digit = 0;
    for (uint32_t i = lo; i < hi; ++i) {
      bool a = false, b = false;
      ReadBit(val, i, a, b);
      if (a) digit |= (1u << (i - lo));
    }
    out += static_cast<char>(digit < 10 ? '0' + digit : 'a' + digit - 10);
  }
  return out;
}

static std::string FormatDecimalXZ(const Logic4Vec& val) {
  char xz = XZDigitChar(ClassifyBits(val, 0, val.width));
  if (xz != 0) return std::string(1, xz);
  return FormatDecimalDigits(val);
}

static std::string FormatUnformatted(const Logic4Vec& val, bool keeps_unknown) {
  std::string out;
  auto add_unit = [&out](uint64_t bits) {
    for (unsigned b = 0; b < 4U; ++b)
      out += static_cast<char>((bits >> (b * 8U)) & 0xFFU);
  };
  for (uint32_t off = 0; off < val.width; off += 32) {
    const Logic4Word& word = val.words[off / 64];
    const uint64_t kMask =
        ~uint32_t{0} >> (32U - std::min(val.width - off, 32U));
    const uint64_t kAval = (word.aval >> (off % 64)) & kMask;
    const uint64_t kBval = (word.bval >> (off % 64)) & kMask;
    if (keeps_unknown) {
      add_unit(kAval);
      add_unit(kBval);
    } else {
      add_unit(kAval & ~kBval);
    }
  }
  return out;
}

std::string FormatArg(const Logic4Vec& val, char letter) {
  switch (letter) {
    case 'h':
    case 'x':
      return FormatRadixXZ(val, 4);
    case 'o':
      return FormatRadixXZ(val, 3);
    case 'b':
      return val.ToString();
    case 'c':
      return std::string(1, static_cast<char>(val.ToUint64() & 0xFFU));
    case 's':
      return FormatValueAsString(val);
    case 'u':
      return FormatUnformatted(val, false);
    case 'z':
      return FormatUnformatted(val, true);
    default:
      return val.is_real ? FormatRealAsInt(val) : FormatDecimalXZ(val);
  }
}

std::string FormatArgAutoSized(const Logic4Vec& val, char letter) {
  std::string text = FormatArg(val, letter);
  if (letter != 'd' || val.is_real) return text;
  return PaddedLeft(text, AutoDecimalFieldWidth(val), ' ');
}

static const char* StrengthMnemonic(uint8_t level) {
  static const char* k_mnemonics[8] = {"Hi", "Sm", "Me", "We",
                                       "La", "Pu", "St", "Su"};
  return k_mnemonics[level & 0x7U];
}

std::string FormatStrength(const NetStrength& ns) {
  auto s0_hi = static_cast<uint8_t>(ns.s0_hi);
  auto s0_lo = static_cast<uint8_t>(ns.s0_lo);
  auto s1_hi = static_cast<uint8_t>(ns.s1_hi);
  auto s1_lo = static_cast<uint8_t>(ns.s1_lo);

  bool drives0 = s0_hi != 0;
  bool drives1 = s1_hi != 0;

  if (!drives0 && !drives1) return "HiZ";

  if (drives0 && drives1) {
    if (s0_hi == s1_hi) return std::string(StrengthMnemonic(s0_hi)) + "X";
    return std::string(1, static_cast<char>('0' + s0_hi)) +
           static_cast<char>('0' + s1_hi) + "X";
  }

  uint8_t hi = drives0 ? s0_hi : s1_hi;
  uint8_t lo = drives0 ? s0_lo : s1_lo;
  char known = drives0 ? '0' : '1';

  if (lo == 0) {
    char ambiguous = drives0 ? 'L' : 'H';
    return std::string(StrengthMnemonic(hi)) + ambiguous;
  }

  if (!ns.IsAmbiguous()) return std::string(StrengthMnemonic(hi)) + known;
  return std::string(1, static_cast<char>('0' + hi)) +
         static_cast<char>('0' + lo) + known;
}

static std::string TrimLeadingZeros(const std::string& full) {
  size_t start = full.find_first_not_of('0');
  if (start == std::string::npos) return "0";
  return full.substr(start);
}

std::string FormatValue(const Logic4Vec& val,
                        const FormatConversion& conversion) {
  static constexpr std::string_view kZeroPadded = "hxob";
  if (conversion.IsReal()) return FormatReal(val, conversion.text);
  if (!conversion.has_width) return FormatArgAutoSized(val, conversion.letter);
  const std::string kText = FormatArg(val, conversion.letter);
  if (kZeroPadded.find(conversion.letter) == std::string_view::npos)
    return PaddedLeft(kText, conversion.width, ' ');
  return PaddedLeft(TrimLeadingZeros(kText), conversion.width, '0');
}

}  // namespace delta
