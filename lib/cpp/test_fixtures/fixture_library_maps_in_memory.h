#pragma once

#include <filesystem>
#include <map>
#include <string>
#include <system_error>
#include <vector>

#include "common/whole_file.h"
#include "parser/library_map.h"

struct LibraryMapsInMemory {
  std::map<std::string, std::string> texts;
  std::map<std::string, std::string> links;
  std::string unresolved;

  bool Load(delta::LibraryMap& map, const std::string& name,
            std::vector<std::string>* errors = nullptr) const {
    delta::LibraryMapFiles files;
    files.resolve = [this](const std::filesystem::path& path,
                           std::error_code& ec) {
      if (path.string() == unresolved) {
        ec = std::make_error_code(std::errc::too_many_symbolic_link_levels);
      }
      const auto kLink = links.find(path.string());
      return kLink == links.end() ? path.lexically_normal()
                                  : std::filesystem::path(kLink->second);
    };
    files.read = [this](const std::filesystem::path& path) {
      delta::WholeFile file;
      const auto kText = texts.find(path.string());
      if (kText == texts.end()) {
        file.failed_step = "open";
        file.reason = "No such file or directory";
      } else {
        file.text = kText->second;
      }
      return file;
    };
    return map.LoadMapFile(name, errors, files);
  }
};
