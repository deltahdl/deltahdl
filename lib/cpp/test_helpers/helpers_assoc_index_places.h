#pragma once

#include <cstddef>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"

namespace delta {

struct IndexSite {
  const char* marker;
  const char* array;
};

inline void ReplaceAll(std::string& text, std::string_view token,
                       const std::string& value) {
  for (size_t at = text.find(token); at != std::string::npos;
       at = text.find(token, at + value.size())) {
    text.replace(at, token.size(), value);
  }
}

inline std::string Keyed(const char* text, const std::string& index_type,
                         const std::string& key) {
  std::string out = text;
  ReplaceAll(out, "{I}", index_type);
  ReplaceAll(out, "{K}", key);
  return out;
}

inline constexpr IndexSite kAssocPlaceSites[] = {
    {"// @01", "s"}, {"// @02", "s"}, {"// @03", "s"}, {"// @04", "s"},
    {"// @05", "s"}, {"// @06", "s"}, {"// @07", "s"}, {"// @08", "s"},
    {"// @09", "s"}, {"// @10", "s"}, {"// @11", "s"}, {"// @12", "s"},
    {"// @13", "s"}, {"// @14", "s"}, {"// @15", "s"}, {"// @16", "s"},
    {"// @17", "s"}};

inline constexpr IndexSite kAssocNameSites[] = {
    {"// @01", "s"}, {"// @02", "s"}, {"// @03", "s"},
    {"// @04", "s"}, {"// @06", "s"}, {"// @07", "s"},
    {"// @08", "s"}, {"// @09", "s"}, {"// @10", "m"}};

inline constexpr IndexSite kAssocScopeSites[] = {
    {"// @01", "s"}, {"// @02", "us"}, {"// @03", "s"}};

inline size_t ReportsUnder(const std::vector<Diagnostic>& diags,
                           std::string_view subclause) {
  size_t count = 0;
  for (const auto& diag : diags) {
    if (diag.subclause == subclause) ++count;
  }
  return count;
}

inline constexpr std::string_view kReadsOutsideProcedures[] = {"// @16",
                                                               "// @17"};

inline std::string WithoutReadsOutsideProcedures(const std::string& text) {
  std::string out;
  size_t start = 0;
  while (start < text.size()) {
    size_t end = text.find('\n', start);
    end = end == std::string::npos ? text.size() : end + 1;
    const std::string_view kLine(text.data() + start, end - start);
    bool outside = false;
    for (std::string_view marker : kReadsOutsideProcedures) {
      outside = outside || kLine.find(marker) != std::string_view::npos;
    }
    if (!outside) out.append(kLine);
    start = end;
  }
  return out;
}

}  // namespace delta
