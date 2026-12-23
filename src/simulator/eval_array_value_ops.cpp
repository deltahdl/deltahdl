#include <algorithm>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <span>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "simulator/eval_array_internal.h"
#include "simulator/evaluation.h"

namespace delta {

static uint64_t ReduceSumVals(const std::vector<uint64_t>& vals) {
  uint64_t result = 0;
  for (auto v : vals) result += v;
  return result;
}

static uint64_t ReduceProductVals(const std::vector<uint64_t>& vals) {
  uint64_t result = 1;
  for (auto v : vals) result *= v;
  return result;
}

static uint64_t ReduceAndVals(const std::vector<uint64_t>& vals) {
  uint64_t result = vals.empty() ? 0 : vals[0];
  for (size_t i = 1; i < vals.size(); ++i) result &= vals[i];
  return result;
}

static uint64_t ReduceOrVals(const std::vector<uint64_t>& vals) {
  uint64_t result = 0;
  for (auto v : vals) result |= v;
  return result;
}

static uint64_t ReduceXorVals(const std::vector<uint64_t>& vals) {
  uint64_t result = 0;
  for (auto v : vals) result ^= v;
  return result;
}

uint64_t ApplyReduction(std::string_view method,
                        const std::vector<uint64_t>& vals) {
  if (method == "sum") return ReduceSumVals(vals);
  if (method == "product") return ReduceProductVals(vals);
  if (method == "and") return ReduceAndVals(vals);
  if (method == "or") return ReduceOrVals(vals);
  if (method == "xor") return ReduceXorVals(vals);
  return 0;
}

static std::span<const Logic4Word> WordsOf(const Logic4Vec& v) {
  return {v.words, v.nwords};
}

static uint64_t KnownOnes(const Logic4Word& word) {
  return word.aval & ~word.bval;
}

static bool IsNegative(const Logic4Vec& v) {
  const uint32_t kTop = v.width - 1;
  return ((KnownOnes(v.words[kTop / 64]) >> (kTop % 64)) & 1U) != 0;
}

static std::weak_ordering CompareIntegral(const Logic4Vec& a,
                                          const Logic4Vec& b, bool is_signed) {
  if (is_signed && IsNegative(a) != IsNegative(b))
    return IsNegative(b) <=> IsNegative(a);
  const std::span<const Logic4Word> kA = WordsOf(a);
  const std::span<const Logic4Word> kB = WordsOf(b);
  return std::lexicographical_compare_three_way(
      kA.rbegin(), kA.rend(), kB.rbegin(), kB.rend(),
      [](const Logic4Word& x, const Logic4Word& y) {
        return KnownOnes(x) <=> KnownOnes(y);
      });
}

static bool ComparesAsText(const Logic4Vec& a, const Logic4Vec& b) {
  return a.is_string || b.is_string;
}

static bool ComparesAsReal(const Logic4Vec& a, const Logic4Vec& b) {
  return a.is_real || b.is_real;
}

bool OrdersBefore(const Logic4Vec& a, const Logic4Vec& b, bool is_signed) {
  if (ComparesAsText(a, b)) return Logic4VecToString(a) < Logic4VecToString(b);
  if (ComparesAsReal(a, b))
    return std::weak_order(RealValueOf(a), RealValueOf(b)) < 0;
  return CompareIntegral(a, b, is_signed) < 0;
}

static bool HoldSameValue(const Logic4Vec& a, const Logic4Vec& b) {
  if (ComparesAsText(a, b)) return Logic4VecToString(a) == Logic4VecToString(b);
  if (ComparesAsReal(a, b))
    return std::weak_order(RealValueOf(a), RealValueOf(b)) == 0;
  return std::ranges::equal(WordsOf(a), WordsOf(b),
                            [](const Logic4Word& x, const Logic4Word& y) {
                              return x.aval == y.aval && x.bval == y.bval;
                            });
}

bool DistinctValues::Add(const Logic4Vec& value) {
  const bool kSeen = std::ranges::any_of(
      seen_, [&](const Logic4Vec& s) { return HoldSameValue(s, value); });
  if (!kSeen) seen_.push_back(value);
  return !kSeen;
}

}  // namespace delta
