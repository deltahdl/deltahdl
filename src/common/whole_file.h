#pragma once

#include <string>
#include <string_view>

namespace delta {

struct WholeFile {
  std::string text;
  std::string failed_step;
  std::string reason;

  bool Read() const { return failed_step.empty(); }

  std::string Failure(std::string_view named) const;
};

WholeFile ReadWholeFile(const std::string& path);

}  // namespace delta
