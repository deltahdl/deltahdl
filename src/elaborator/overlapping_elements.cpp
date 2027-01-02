#include "elaborator/overlapping_elements.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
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
      AddSelects(kText, i);
    }
  }

  std::vector<ElementPair> Take() {
    for (std::size_t i = 0; i < elements_.size(); ++i) PairWithHolders(i);
    for (auto& base : selects_) PairSelects(base.second);
    std::ranges::sort(pairs_);
    const auto kRepeated = std::ranges::unique(pairs_);
    pairs_.erase(kRepeated.begin(), kRepeated.end());
    return std::move(pairs_);
  }

 private:
  struct Selects {
    std::vector<Span> last;
    std::multimap<int64_t, std::size_t> inner;
  };

  void AddSelects(std::string_view text, std::size_t i) {
    for (std::size_t close = text.find(']'); close != std::string_view::npos;
         close = text.find(']', close + 1)) {
      const std::optional<TrailingSelect> kSelect =
          SplitTrailingSelect(text.substr(0, close + 1));
      if (!kSelect) continue;
      Selects& selects = selects_[kSelect->base];
      if (close + 1 == text.size()) {
        selects.last.push_back({*kSelect, i});
      } else {
        selects.inner.emplace(kSelect->low, i);
      }
    }
  }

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

  void PairSelects(Selects& selects) {
    PairSpans(selects.last);
    for (const Span& span : selects.last) {
      const auto kEnd = selects.inner.upper_bound(span.select.high);
      for (auto it = selects.inner.lower_bound(span.select.low); it != kEnd;
           ++it)
        Add(span.element, it->second);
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
  std::unordered_map<std::string_view, Selects> selects_;
  std::vector<ElementPair> pairs_;
};

}  // namespace

std::vector<ElementPair> OverlappingElements(
    const std::vector<WrittenElement>& elements) {
  return OverlapFinder(elements).Take();
}

}  // namespace delta
