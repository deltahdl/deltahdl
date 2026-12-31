#pragma once

#include <map>
#include <string>

#include "common/whole_file.h"
#include "preprocessor/preprocessor.h"

struct IncludeFilesInMemory {
  std::map<std::string, std::string> texts;
  std::string unreadable;

  delta::PreprocConfig Config() const {
    delta::PreprocConfig config;
    config.include_files.exists = [this](const std::string& path) {
      return path == unreadable || texts.contains(path);
    };
    config.include_files.read = [this](const std::string& path) {
      delta::WholeFile file;
      const auto kText = texts.find(path);
      if (kText == texts.end()) {
        file.failed_step = "read";
        file.reason = "Is a directory";
      } else {
        file.text = kText->second;
      }
      return file;
    };
    return config;
  }
};
