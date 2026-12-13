#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "simulator/coverage.h"
#include "simulator/coverage_types.h"

namespace delta {

std::string CoverageDB::StateBinName(std::string_view base, int64_t index) {
  return std::string(base) + "[" + std::to_string(index) + "]";
}

std::vector<CoverBin> CoverageDB::OpenArrayValueBins(
    std::string_view base, const std::vector<int64_t>& values) {
  std::vector<CoverBin> bins;
  for (int64_t value : values) {
    bool seen = false;
    for (const auto& existing : bins) {
      if (!existing.values.empty() && existing.values.front() == value) {
        seen = true;
        break;
      }
    }
    if (seen) continue;
    CoverBin bin;
    bin.name = StateBinName(base, value);
    bin.kind = CoverBinKind::kExplicit;
    bin.values = {value};
    bins.push_back(std::move(bin));
  }
  return bins;
}

static std::string FormatReal(double value) {
  char buf[64];
  std::snprintf(buf, sizeof(buf), "%g", value);
  std::string text(buf);
  if (text.find('.') == std::string::npos &&
      text.find('e') == std::string::npos &&
      text.find('n') == std::string::npos) {
    text += ".0";
  }
  return text;
}

std::vector<RealInterval> CoverageDB::RealRangeIntervals(double low,
                                                         double high,
                                                         double interval,
                                                         bool uses_dollar) {
  std::vector<RealInterval> result;
  if (uses_dollar) {
    result.push_back({low, high, true});
    return result;
  }
  constexpr double kEps = 1e-9;
  double width = high - low;
  if (interval <= 0.0 || width <= interval + kEps) {
    result.push_back({low, high, true});
    return result;
  }
  int count = static_cast<int>(std::ceil(width / interval - kEps));
  if (count < 1) count = 1;
  for (int i = 0; i < count; ++i) {
    bool last = (i == count - 1);
    double lo = low + static_cast<double>(i) * interval;
    double hi = last ? high : low + static_cast<double>(i + 1) * interval;
    result.push_back({lo, hi, last});
  }
  return result;
}

std::string CoverageDB::RealIntervalBinName(std::string_view base,
                                            const RealInterval& interval) {
  return std::string(base) + "[" + FormatReal(interval.low) + ":" +
         FormatReal(interval.high) + (interval.high_inclusive ? "]" : ")");
}

std::string CoverageDB::RealValueBinName(std::string_view base, double value) {
  return std::string(base) + "[" + FormatReal(value) + "]";
}

static bool IntervalsIdentical(const RealInterval& a, const RealInterval& b) {
  constexpr double kEps = 1e-9;
  return std::fabs(a.low - b.low) < kEps && std::fabs(a.high - b.high) < kEps &&
         a.high_inclusive == b.high_inclusive;
}

std::vector<RealInterval> CoverageDB::MergeIdenticalIntervals(
    const std::vector<RealInterval>& intervals) {
  std::vector<RealInterval> merged;
  for (const auto& iv : intervals) {
    bool duplicate = false;
    for (const auto& kept : merged) {
      if (IntervalsIdentical(iv, kept)) {
        duplicate = true;
        break;
      }
    }
    if (!duplicate) merged.push_back(iv);
  }
  return merged;
}

std::pair<double, double> CoverageDB::ToleranceRange(double value,
                                                     double tolerance,
                                                     bool is_percent) {
  double delta = is_percent ? std::fabs(value) * tolerance / 100.0 : tolerance;
  if (delta < 0.0) delta = -delta;
  return {value - delta, value + delta};
}

std::vector<std::vector<int64_t>> CoverageDB::ExpandSetTransition(
    const std::vector<std::vector<int64_t>>& steps) {
  std::vector<std::vector<int64_t>> result;
  if (steps.empty()) return result;
  result.push_back({});
  for (const auto& step : steps) {
    std::vector<std::vector<int64_t>> next;
    for (const auto& prefix : result) {
      for (int64_t value : step) {
        std::vector<int64_t> seq = prefix;
        seq.push_back(value);
        next.push_back(std::move(seq));
      }
    }
    result = std::move(next);
  }
  return result;
}

std::string CoverageDB::TransitionArrayBinName(
    std::string_view base, const std::vector<int64_t>& transition) {
  std::string name(base);
  name += '[';
  for (size_t i = 0; i < transition.size(); ++i) {
    if (i != 0) name += "=>";
    name += std::to_string(transition[i]);
  }
  name += ']';
  return name;
}

bool CoverageDB::DefaultSequenceTransitionIncrements(
    bool any_nondefault_incremented, bool any_pending) {
  return !any_nondefault_incremented && !any_pending;
}

std::vector<int64_t> CoverageDB::ExpandWildcardValue(int64_t pattern,
                                                     uint64_t care_mask,
                                                     uint32_t width) {
  if (width == 0 || width > 63) return {};
  uint64_t width_mask = (uint64_t{1} << width) - 1;
  uint64_t fixed = static_cast<uint64_t>(pattern) & care_mask & width_mask;
  std::vector<uint32_t> wild_positions;
  for (uint32_t b = 0; b < width; ++b) {
    if ((care_mask & (uint64_t{1} << b)) == 0) wild_positions.push_back(b);
  }
  std::vector<int64_t> out;
  uint64_t combos = uint64_t{1} << wild_positions.size();
  out.reserve(combos);
  for (uint64_t c = 0; c < combos; ++c) {
    uint64_t v = fixed;
    for (size_t i = 0; i < wild_positions.size(); ++i) {
      if (c & (uint64_t{1} << i)) v |= (uint64_t{1} << wild_positions[i]);
    }
    out.push_back(static_cast<int64_t>(v));
  }
  return out;
}

int64_t CoverageDB::CastToEffectiveType(int64_t value,
                                        CoverpointEffectiveType eff) {
  if (eff.width == 0) return 0;
  if (eff.width >= 64) return value;
  uint64_t mask = (uint64_t{1} << eff.width) - 1;
  uint64_t bits = static_cast<uint64_t>(value) & mask;
  if (eff.is_signed && (bits & (uint64_t{1} << (eff.width - 1)))) bits |= ~mask;
  return static_cast<int64_t>(bits);
}

int64_t CoverageDB::EffectiveTypeMax(CoverpointEffectiveType eff) {
  if (eff.width == 0) return 0;
  if (eff.width >= 64) return INT64_MAX;
  if (eff.is_signed)
    return static_cast<int64_t>((uint64_t{1} << (eff.width - 1)) - 1U);
  return static_cast<int64_t>((uint64_t{1} << eff.width) - 1U);
}

BinValueResolution CoverageDB::ResolveBinValue(int64_t value,
                                               bool value_is_signed,
                                               bool value_has_xz,
                                               bool is_wildcard,
                                               CoverpointEffectiveType eff) {
  if (value_has_xz && !is_wildcard) return BinValueResolution::kUnknownBits;
  if (!eff.is_signed && value_is_signed && value < 0)
    return BinValueResolution::kUnsignedNegative;
  bool fits = value_is_signed && eff.is_signed
                  ? CastToEffectiveType(value, eff) == value
                  : value >= 0 && value <= EffectiveTypeMax({eff.width, false});
  if (!fits) return BinValueResolution::kValueChanged;
  return BinValueResolution::kOk;
}

bool CoverageDB::SingletonValueParticipates(BinValueResolution resolution) {
  return resolution == BinValueResolution::kOk;
}

}  // namespace delta
