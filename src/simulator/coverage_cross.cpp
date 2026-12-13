#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <ostream>
#include <string>
#include <vector>

#include "simulator/coverage.h"
#include "simulator/coverage_types.h"

namespace delta {

namespace {

std::vector<size_t> ContributingBins(const CoverGroup& group,
                                     const std::string& name) {
  std::vector<size_t> contributing;
  for (const auto& cp : group.coverpoints) {
    if (cp.name != name) continue;
    for (size_t i = 0; i < cp.bins.size(); ++i) {
      CoverBinKind kind = cp.bins[i].kind;
      if (kind == CoverBinKind::kDefault ||
          kind == CoverBinKind::kDefaultSequence ||
          kind == CoverBinKind::kIgnore || kind == CoverBinKind::kIllegal) {
        continue;
      }
      contributing.push_back(i);
    }
    break;
  }
  return contributing;
}

}  // namespace

std::vector<std::vector<size_t>> CoverageDB::CrossProductTuples(
    const CoverGroup* group, const CrossCover* cross) {
  std::vector<std::vector<size_t>> per_point;
  per_point.reserve(cross->coverpoint_names.size());
  std::vector<size_t> counts;
  counts.reserve(cross->coverpoint_names.size());
  for (const auto& name : cross->coverpoint_names) {
    per_point.push_back(ContributingBins(*group, name));
    counts.push_back(per_point.back().size());
  }
  std::vector<std::vector<size_t>> tuples = EnumerateCrossProducts(counts);
  for (auto& tuple : tuples) {
    for (size_t i = 0; i < tuple.size(); ++i) tuple[i] = per_point[i][tuple[i]];
  }
  return tuples;
}

std::string CoverageDB::CrossProductName(const CoverGroup* group,
                                         const CrossCover* cross,
                                         const std::vector<size_t>& tuple) {
  std::string name = "<";
  for (size_t i = 0; i < tuple.size(); ++i) {
    if (i != 0) name += ',';
    for (const auto& cp : group->coverpoints) {
      if (cp.name == cross->coverpoint_names[i]) {
        name += cp.bins[tuple[i]].name;
        break;
      }
    }
  }
  return name + ">";
}

std::vector<int64_t> CoverageDB::BinsofBinValues(const CoverBin& bin) {
  if (!bin.transitions.empty()) {
    std::vector<int64_t> last_values;
    for (const auto& seq : bin.transitions) {
      if (!seq.empty()) last_values.push_back(seq.back());
    }
    return last_values;
  }
  return bin.values;
}

std::vector<std::vector<size_t>> CoverageDB::EnumerateCrossProducts(
    const std::vector<size_t>& per_point_bin_counts) {
  std::vector<std::vector<size_t>> products;
  if (per_point_bin_counts.empty()) return products;
  for (size_t count : per_point_bin_counts) {
    if (count == 0) return products;
  }
  std::vector<size_t> idx(per_point_bin_counts.size(), 0);
  while (true) {
    products.push_back(idx);
    size_t pos = per_point_bin_counts.size();
    while (true) {
      --pos;
      if (++idx[pos] < per_point_bin_counts[pos]) break;
      idx[pos] = 0;
      if (pos == 0) return products;
    }
  }
}

static void ReportMissingBinsOf(const CoverGroup& group,
                                const CrossCover& cross, std::ostream& os) {
  std::vector<const CrossBin*> missing;
  for (const CrossBin& bin : cross.bins) {
    if (bin.hit_count < bin.at_least) missing.push_back(&bin);
  }
  if (missing.empty()) return;
  os << "cross " << group.name << "." << cross.name << ": " << missing.size()
     << " cross bins missing\n";
  size_t shown =
      std::min(missing.size(),
               static_cast<size_t>(cross.option.cross_num_print_missing));
  for (size_t i = 0; i < shown; ++i) os << "  " << missing[i]->name << "\n";
}

void CoverageDB::ReportMissingCrossBins(std::ostream& os) const {
  for (const CoverGroup& group : groups_) {
    for (const CrossCover& cross : group.crosses) {
      if (cross.option.cross_num_print_missing > 0) {
        ReportMissingBinsOf(group, cross, os);
      }
    }
  }
}

}  // namespace delta
