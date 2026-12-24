#include "simulator/returned_rows.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/eval_call_result.h"
#include "simulator/evaluation.h"

namespace delta {

namespace {

struct ReturnedRows {
  size_t start = 0;
  size_t count = 1;
  bool in_range = true;
};

ReturnedRows RowsAtIndex(const ReturnedAggregate& returned,
                         const Logic4Vec& index) {
  ReturnedRows rows;
  for (size_t m = 0; m < returned.dim_sizes.size(); ++m) {
    const int64_t kSize = returned.dim_sizes[m];
    if (m > 0) {
      rows.count *= static_cast<size_t>(kSize);
      continue;
    }
    const int64_t kLo = static_cast<int32_t>(returned.dim_los[m]);
    const int64_t kAt = SelectBoundValue(index);
    const int64_t kPos =
        returned.dim_descending[m] ? kLo + kSize - 1 - kAt : kAt - kLo;
    if (!index.IsKnown() || kPos < 0 || kPos >= kSize) rows.in_range = false;
    rows.start =
        rows.start * static_cast<size_t>(kSize) + static_cast<size_t>(kPos);
  }
  rows.start *= rows.count;
  return rows;
}

}  // namespace

std::vector<Logic4Vec> ElementsOfRow(const ReturnedAggregate& returned,
                                     const Logic4Vec& index, Arena& arena) {
  const size_t kSize = returned.elements.size();
  const ReturnedRows kRows = RowsAtIndex(returned, index);
  const size_t kFirst = kRows.in_range ? std::min(kRows.start, kSize) : kSize;
  const size_t kLast = std::min(kFirst + kRows.count, kSize);
  std::vector<Logic4Vec> out(
      returned.elements.begin() + static_cast<std::ptrdiff_t>(kFirst),
      returned.elements.begin() + static_cast<std::ptrdiff_t>(kLast));
  out.resize(kRows.count, MissingElementOf(returned, arena));
  return out;
}

}  // namespace delta
