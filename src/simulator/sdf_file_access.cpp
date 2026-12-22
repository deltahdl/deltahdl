#include "simulator/sdf_file_access.h"

#include <cstdio>
#include <fstream>
#include <ios>
#include <memory>
#include <optional>
#include <ostream>
#include <string>
#include <utility>

#include "common/whole_file.h"

namespace delta {

std::optional<std::string> ReadSdfText(const std::string& name) {
  WholeFile file = ReadWholeFile(std::fopen(name.c_str(), "rb"));
  if (!file.Read()) return std::nullopt;
  return std::move(file.text);
}

std::unique_ptr<std::ostream> OpenSdfLog(const std::string& name) {
  std::ofstream log(name, std::ios::app);
  if (!log.is_open()) return nullptr;
  return std::make_unique<std::ofstream>(std::move(log));
}

}  // namespace delta
