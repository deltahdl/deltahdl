#pragma once

#include <functional>
#include <memory>
#include <optional>
#include <ostream>
#include <string>

namespace delta {

std::optional<std::string> ReadSdfText(const std::string& name);
std::unique_ptr<std::ostream> OpenSdfLog(const std::string& name);

struct SdfFileAccess {
  std::function<std::optional<std::string>(const std::string& name)> read =
      ReadSdfText;
  std::function<std::unique_ptr<std::ostream>(const std::string& name)>
      open_log = OpenSdfLog;
};

}  // namespace delta
