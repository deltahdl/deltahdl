#include "elaborator/overlapping_elements.h"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "elaborator/elaborator_process_validate.h"

namespace delta {

namespace {

struct Span {
  TrailingSelect select;
  std::size_t element;
};

class OverlapFinder {
 public:
  explicit OverlapFinder(const std::vector<WrittenElement>& elements)
      : elements_(elements) {
    for (std::size_t i = 0; i < elements.size(); ++i) {
      const std::string_view kText = elements[i].text;
      whole_[kText].push_back(i);
      if (const std::optional<TrailingSelect> kLast =
              SplitTrailingSelect(kText))
        spans_[kLast->base].push_back({*kLast, i});
    }
  }

  std::vector<ElementPair> Take() {
    for (std::size_t i = 0; i < elements_.size(); ++i) PairWithHolders(i);
    for (auto& base : spans_) PairSpans(base.second);
    std::ranges::sort(pairs_);
    const auto kRepeated = std::ranges::unique(pairs_);
    pairs_.erase(kRepeated.begin(), kRepeated.end());
    return std::move(pairs_);
  }

 private:
  void Add(std::size_t a, std::size_t b) {
    if (a != b &&
        (elements_[a].excludes_others || elements_[b].excludes_others))
      pairs_.push_back({std::min(a, b), std::max(a, b)});
  }

  void PairWithHolders(std::size_t i) {
    const std::string_view kText = elements_[i].text;
    std::size_t end = 0;
    while (end != std::string_view::npos) {
      end = kText.find_first_of(".[", end + 1);
      const auto kHolders = whole_.find(kText.substr(0, end));
      if (kHolders == whole_.end()) continue;
      for (const std::size_t kHolder : kHolders->second) Add(i, kHolder);
    }
  }

  void PairSpans(std::vector<Span>& spans) {
    std::ranges::sort(spans, {}, [](const Span& s) { return s.select.low; });
    for (std::size_t i = 0; i < spans.size(); ++i) {
      for (std::size_t j = i + 1;
           j < spans.size() && spans[j].select.low <= spans[i].select.high; ++j)
        Add(spans[i].element, spans[j].element);
    }
  }

  const std::vector<WrittenElement>& elements_;
  std::unordered_map<std::string_view, std::vector<std::size_t>> whole_;
  std::unordered_map<std::string_view, std::vector<Span>> spans_;
  std::vector<ElementPair> pairs_;
};

}  // namespace

std::vector<ElementPair> OverlappingElements(
    const std::vector<WrittenElement>& elements) {
  return OverlapFinder(elements).Take();
}

}  // namespace delta
