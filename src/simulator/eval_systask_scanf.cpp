#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/evaluation.h"
#include "simulator/scan_input.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/wide_arith.h"

namespace delta {

Logic4Vec ScanStringToVec(Arena& arena, const std::string& str,
                          uint32_t width) {
  const uint32_t kBytes = (width + 7) / 8;
  Logic4Vec vec = MakeLogic4VecVal(arena, kBytes * 8, 0);
  const size_t kKept = std::min<size_t>(str.size(), kBytes);
  for (size_t i = 0; i < kKept; ++i) {
    const auto kByte = static_cast<uint8_t>(str[str.size() - 1 - i]);
    vec.words[i / 8].aval |= uint64_t{kByte} << (i % 8 * 8);
  }
  return ResizeToWidth(vec, width, arena);
}

namespace {

constexpr std::string_view kDecimalDigits = "0123456789";
constexpr std::string_view kUnknownDigits = "xXzZ?";

bool IsOneOf(char c, std::string_view set) {
  return set.find(c) != std::string_view::npos;
}

class ScanField {
 public:
  ScanField(ScanInput& input, size_t most) : input_(input), left_(most) {}

  int Look(size_t ahead = 0) {
    return ahead < left_ ? input_.Look(ahead) : EOF;
  }

  bool At(std::string_view set, size_t ahead = 0) {
    return IsOneOf(static_cast<char>(Look(ahead)), set);
  }

  char Take() {
    --left_;
    return input_.Take();
  }

  std::string TakeWhile(std::string_view set) {
    std::string taken;
    while (At(set)) taken += Take();
    return taken;
  }

  std::string TakeWord(size_t most) {
    std::string taken;
    while (taken.size() < most && Look() != EOF && !input_.AtSpace())
      taken += Take();
    return taken;
  }

 private:
  ScanInput& input_;
  size_t left_;
};

struct ScanTarget {
  const Expr* dest;
  SimContext& ctx;
  Arena& arena;

  uint32_t Width() const {
    if (dest == nullptr) return 32;
    return std::max(EvalExpr(dest, ctx, arena).width, uint32_t{1});
  }

  void Put(const Logic4Vec& value) const {
    if (dest != nullptr) StoreTaskResult(dest, value, ctx, arena);
  }

  void PutText(const std::string& text) const {
    if (dest != nullptr) StoreStringResult(dest, text, ctx, arena);
  }
};

struct ScanDigit {
  int val;
  bool is_x;
  bool is_z;
};

ScanDigit DigitOf(char c) {
  const auto kLower =
      static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
  return {.val = static_cast<int>(
              std::string_view("0123456789abcdef").find(kLower)),
          .is_x = kLower == 'x',
          .is_z = kLower == 'z' || c == '?'};
}

void WriteDigitBits(const ScanDigit& d, uint32_t base, uint32_t bits_per_digit,
                    Logic4Vec& vec) {
  for (uint32_t b = 0; b < bits_per_digit; ++b) {
    const uint32_t kBit = base + b;
    const bool kOne = ((static_cast<uint32_t>(d.val) >> b) & 1U) != 0;
    const bool kAval = d.is_x || (!d.is_z && kOne);
    const bool kBval = d.is_x || d.is_z;
    vec.words[kBit / 64].aval |= static_cast<uint64_t>(kAval) << (kBit % 64);
    vec.words[kBit / 64].bval |= static_cast<uint64_t>(kBval) << (kBit % 64);
  }
}

Logic4Vec PackDigits(const std::vector<ScanDigit>& digits,
                     uint32_t bits_per_digit, Arena& arena) {
  const auto kCount = static_cast<uint32_t>(digits.size());
  Logic4Vec vec = MakeLogic4VecVal(arena, kCount * bits_per_digit, 0);
  for (uint32_t i = 0; i < kCount; ++i) {
    WriteDigitBits(digits[kCount - 1 - i], i * bits_per_digit, bits_per_digit,
                   vec);
  }
  return vec;
}

Logic4Vec FilledWith(char digit, Arena& arena) {
  Logic4Vec fill = PackDigits({DigitOf(digit)}, 1, arena);
  fill.fills_width = true;
  return fill;
}

std::optional<Logic4Vec> ReadBasedNumber(ScanField& field,
                                         std::string_view digits, uint32_t bits,
                                         Arena& arena) {
  if (!field.At(digits)) return std::nullopt;
  const std::string kText = field.TakeWhile(std::string(digits) + '_');
  std::vector<ScanDigit> values;
  values.reserve(kText.size());
  for (const char kDigit : kText) {
    if (kDigit != '_') values.push_back(DigitOf(kDigit));
  }
  return PackDigits(values, bits, arena);
}

void AppendDecimalDigit(uint64_t digit, Logic4Vec& value) {
  constexpr uint64_t kLowHalf = 0xFFFFFFFF;
  uint64_t carry = digit;
  for (uint32_t i = 0; i < value.nwords; ++i) {
    uint64_t& word = value.words[i].aval;
    const uint64_t kLow = (word & kLowHalf) * 10 + carry;
    const uint64_t kHigh = (word >> 32U) * 10 + (kLow >> 32U);
    word = (kHigh << 32U) | (kLow & kLowHalf);
    carry = kHigh >> 32U;
  }
}

std::optional<Logic4Vec> ReadDecimalNumber(ScanField& field, Arena& arena) {
  const bool kNegative = field.At("-");
  if (field.At("+-")) field.Take();
  if (field.At(kUnknownDigits)) return FilledWith(field.Take(), arena);
  if (!field.At(kDecimalDigits)) return std::nullopt;
  const std::string kText = field.TakeWhile("0123456789_");
  const uint32_t kWidth = static_cast<uint32_t>(kText.size()) * 4 + 1;
  Logic4Vec magnitude = MakeLogic4VecVal(arena, kWidth, 0);
  for (const char kDigit : kText) {
    if (kDigit != '_')
      AppendDecimalDigit(static_cast<uint64_t>(kDigit - '0'), magnitude);
  }
  Logic4Vec value = EvalWideArith(
      kNegative ? TokenKind::kMinus : TokenKind::kPlus,
      MakeLogic4VecVal(arena, kWidth, 0), magnitude,
      {.width = kWidth, .is_signed = false, .exponent_is_signed = false},
      arena);
  value.is_signed = kNegative;
  return value;
}

std::string TakeRealExponent(ScanField& field) {
  if (!field.At("eE")) return "";
  const size_t kDigitsAt = field.At("+-", 1) ? 2 : 1;
  if (!field.At(kDecimalDigits, kDigitsAt)) return "";
  std::string exponent;
  while (exponent.size() < kDigitsAt) exponent += field.Take();
  return exponent + field.TakeWhile(kDecimalDigits);
}

std::optional<double> TakeRealNumber(ScanField& field) {
  std::string text;
  if (field.At("+-")) text += field.Take();
  const size_t kSign = text.size();
  text += field.TakeWhile(kDecimalDigits);
  size_t digits = text.size() - kSign;
  if (field.At(".")) {
    text += field.Take();
    const std::string kFraction = field.TakeWhile(kDecimalDigits);
    digits += kFraction.size();
    text += kFraction;
  }
  if (digits == 0) return std::nullopt;
  text += TakeRealExponent(field);
  return std::strtod(text.c_str(), nullptr);
}

double ScaleScannedTime(double value, SimContext& ctx) {
  const TimeFormatSpec& format = ctx.GetTimeFormat();
  const double kPlaces = std::pow(10.0, format.precision_number);
  const double kShifted = value * kPlaces;
  const double kRounded =
      std::floor(kShifted + 0.5 + std::fabs(kShifted) * 1e-12) / kPlaces;
  const TimeScale& scale = ActiveInstanceTimeScale(ctx);
  return kRounded *
         std::pow(10.0, format.units_number - static_cast<int>(scale.unit)) /
         scale.magnitude;
}

std::optional<Logic4Vec> ReadRealNumber(ScanField& field, bool is_time,
                                        SimContext& ctx, Arena& arena) {
  const std::optional<double> kRead = TakeRealNumber(field);
  if (!kRead.has_value()) return std::nullopt;
  return MakeRealVec(arena, is_time ? ScaleScannedTime(*kRead, ctx) : *kRead,
                     64);
}

std::optional<Logic4Vec> ReadNumber(char code, ScanField& field,
                                    SimContext& ctx, Arena& arena) {
  switch (code) {
    case 'b':
      return ReadBasedNumber(field, "01xXzZ?", 1, arena);
    case 'o':
      return ReadBasedNumber(field, "01234567xXzZ?", 3, arena);
    case 'h':
    case 'x':
      return ReadBasedNumber(field, "0123456789abcdefABCDEFxXzZ?", 4, arena);
    case 'd':
      return ReadDecimalNumber(field, arena);
    default:
      return ReadRealNumber(field, code == 't', ctx, arena);
  }
}

bool ScanNumber(char code, ScanField& field, const ScanTarget& target) {
  if (!IsOneOf(code, "bohxdfegt")) return false;
  const std::optional<Logic4Vec> kRead =
      ReadNumber(code, field, target.ctx, target.arena);
  if (!kRead.has_value()) return false;
  target.Put(*kRead);
  return true;
}

uint64_t NativeWord(const std::string& data, size_t index) {
  uint64_t word = 0;
  for (size_t i = 0; i < 4; ++i)
    word |= uint64_t{static_cast<uint8_t>(data[index * 4 + i])} << (i * 8);
  return word;
}

bool ScanBinaryData(ScanField& field, bool is_4state,
                    const ScanTarget& target) {
  const uint32_t kChunks = (target.Width() + 31) / 32;
  const size_t kPlanes = is_4state ? 2 : 1;
  const size_t kBytes = kChunks * kPlanes * 4;
  std::string data;
  while (data.size() < kBytes && field.Look() != EOF) data += field.Take();
  if (data.size() < kBytes) return false;
  Logic4Vec value = MakeLogic4VecVal(target.arena, kChunks * 32, 0);
  for (uint32_t i = 0; i < kChunks; ++i) {
    Logic4Word& word = value.words[i / 2];
    word.aval |= NativeWord(data, i * kPlanes) << (i % 2 * 32);
    if (is_4state)
      word.bval |= NativeWord(data, i * kPlanes + 1) << (i % 2 * 32);
  }
  target.Put(value);
  return true;
}

std::string_view ValuesAfterStrength(const std::string& strength) {
  if (strength == "Hi") return "Z";
  for (const std::string_view kMnemonic :
       {"Su", "St", "Pu", "La", "We", "Me", "Sm"}) {
    if (strength == kMnemonic) return "01XLH";
  }
  const bool kLevels =
      strength.size() == 2 &&
      strength.find_first_not_of("01234567") == std::string::npos;
  return kLevels ? "01X" : "";
}

bool ScanStrength(ScanField& field, const ScanTarget& target) {
  const std::string_view kValues = ValuesAfterStrength(field.TakeWord(2));
  if (!field.At(kValues)) return false;
  const char kValue = field.Take();
  const std::vector<ScanDigit> kBit = {{.val = kValue == '1' ? 1 : 0,
                                        .is_x = IsOneOf(kValue, "XLH"),
                                        .is_z = kValue == 'Z'}};
  target.Put(PackDigits(kBit, 1, target.arena));
  return true;
}

bool ScanWord(ScanField& field, const ScanTarget& target) {
  const std::string kWord = field.TakeWord(std::numeric_limits<size_t>::max());
  if (kWord.empty()) return false;
  target.PutText(kWord);
  return true;
}

bool ScanCharacter(ScanField& field, const ScanTarget& target) {
  if (field.Look() == EOF) return false;
  target.PutText(std::string(1, field.Take()));
  return true;
}

bool ScanFieldOf(char code, ScanField& field, const ScanTarget& target) {
  switch (code) {
    case 'u':
    case 'z':
      return ScanBinaryData(field, code == 'z', target);
    case 'v':
      return ScanStrength(field, target);
    case 's':
      return ScanWord(field, target);
    default:
      return ScanNumber(code, field, target);
  }
}

struct ScanSpec {
  bool suppress;
  size_t width;
  char code;
};

ScanSpec ParseScanSpec(const std::string& fmt, size_t& at) {
  ++at;
  const bool kSuppress = fmt[at] == '*';
  if (kSuppress) ++at;
  size_t width = 0;
  for (; IsOneOf(fmt[at], kDecimalDigits); ++at)
    width = width * 10 + static_cast<size_t>(fmt[at] - '0');
  return {.suppress = kSuppress,
          .width = width == 0 ? std::numeric_limits<size_t>::max() : width,
          .code = static_cast<char>(
              std::tolower(static_cast<unsigned char>(fmt[at])))};
}

bool RefusesUnpackedAggregate(const Expr* dest, char code, SimContext& ctx) {
  if (!IsOneOf(code, "hxdobcuz") ||
      ClassifyUnpackedAggregate(dest, ctx) == UnpackedAggregateKind::kNone)
    return false;
  ctx.GetDiag().Warning(dest->range.start,
                        std::string("$fscanf/$sscanf: %") + code +
                            " may not read into unpacked aggregate '" +
                            std::string(NameAsWritten(*dest)) + "'",
                        Subclause("21.3.4.3"));
  return true;
}

class Scanner {
 public:
  Scanner(const Expr* call, ScanInput& input, SimContext& ctx, Arena& arena)
      : call_(call), input_(input), ctx_(ctx), arena_(arena) {}

  uint32_t Run(const std::string& fmt) {
    for (size_t at = 0; at < fmt.size(); ++at) {
      if (input_.EndDetected() || !Follow(fmt, at))
        return input_.EndDetected() && !converted_ ? 0xFFFFFFFF : assigned_;
    }
    return assigned_;
  }

 private:
  bool Follow(const std::string& fmt, size_t& at) {
    if (input_.IsSpace(fmt[at])) {
      if (input_.Look() == EOF) return false;
      input_.DropSpaces();
      return true;
    }
    if (fmt[at] != '%') return Match(fmt[at]);
    const ScanSpec kSpec = ParseScanSpec(fmt, at);
    return kSpec.code == '%' ? Match('%') : Convert(kSpec);
  }

  bool Match(char expected) {
    if (input_.Look() != static_cast<unsigned char>(expected)) return false;
    input_.Take();
    return true;
  }

  bool Convert(const ScanSpec& spec) {
    const Expr* dest = nullptr;
    if (!spec.suppress) {
      if (assigned_ + 2 == call_->args.size()) return false;
      dest = call_->args[assigned_ + 2];
      if (RefusesUnpackedAggregate(dest, spec.code, ctx_)) return false;
    }
    LhsIndexPin pin(dest, ctx_, arena_);
    if (!ReadField(spec, {.dest = dest, .ctx = ctx_, .arena = arena_}))
      return false;
    converted_ = true;
    if (!spec.suppress) ++assigned_;
    return true;
  }

  bool ReadField(const ScanSpec& spec, const ScanTarget& target) {
    if (spec.code == 'm') {
      target.PutText(
          FormatDisplay("%m", {}, {.ctx = &ctx_, .loc = call_->range.start}));
      return true;
    }
    ScanField field(input_, spec.width);
    if (spec.code == 'c') return ScanCharacter(field, target);
    input_.DropSpaces();
    return ScanFieldOf(spec.code, field, target);
  }

  const Expr* call_;
  ScanInput& input_;
  SimContext& ctx_;
  Arena& arena_;
  uint32_t assigned_ = 0;
  bool converted_ = false;
};

std::string PackedText(const Logic4Vec& value) {
  std::string text;
  for (uint32_t i = (value.width + 7) / 8; i-- > 0;) {
    const auto kChar =
        static_cast<char>(value.words[i / 8].aval >> (i % 8 * 8));
    if (kChar != '\0' || !value.is_string) text += kChar;
  }
  return text;
}

std::optional<std::string> SscanfText(const Expr* str, SimContext& ctx,
                                      Arena& arena) {
  if (ClassifyUnpackedAggregate(str, ctx) == UnpackedAggregateKind::kByteArray)
    return BytesOfArray(str->text, ctx);
  const Logic4Vec kValue = EvalExpr(str, ctx, arena);
  if (HasUnknownBits(kValue)) return std::nullopt;
  return PackedText(kValue);
}

}  // namespace

void StoreConvertedText(char conversion, const std::string& text,
                        const Expr* dest, SimContext& ctx, Arena& arena) {
  LhsIndexPin pin(dest, ctx, arena);
  if (conversion == 's') {
    StoreStringResult(dest, text, ctx, arena);
    return;
  }
  Logic4Vec stored =
      text.empty() ? MakeLogic4VecVal(arena, 1, 0) : FilledWith('x', arena);
  ScanInput input(text);
  ScanField field(input, text.size());
  const std::optional<Logic4Vec> kNumber =
      ReadNumber(conversion, field, ctx, arena);
  if (kNumber.has_value() && field.Look() == EOF) stored = *kNumber;
  StoreTaskResult(dest, stored, ctx, arena);
}

uint32_t RunScanf(const Expr* call, ScanInput& input, SimContext& ctx,
                  Arena& arena) {
  const Expr* format = call->args[1];
  return Scanner(call, input, ctx, arena)
      .Run(format->kind == ExprKind::kStringLiteral
               ? PackedText(EvalExpr(format, ctx, arena))
               : ResolveFormatArg(format, ctx, arena));
}

Logic4Vec EvalSscanf(const Expr* expr, SimContext& ctx, Arena& arena) {
  const std::optional<std::string> kText =
      SscanfText(expr->args[0], ctx, arena);
  if (!kText.has_value() || HasUnknownBits(EvalExpr(expr->args[1], ctx, arena)))
    return MakeLogic4VecVal(arena, 32, 0xFFFFFFFF);
  ScanInput input(*kText);
  return MakeLogic4VecVal(arena, 32, RunScanf(expr, input, ctx, arena));
}

}  // namespace delta
