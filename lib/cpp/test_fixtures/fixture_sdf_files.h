#pragma once

#include <map>
#include <memory>
#include <optional>
#include <ostream>
#include <sstream>
#include <string>

#include "simulator/sdf_file_access.h"
#include "simulator/sim_context.h"

struct SdfFilesInMemory {
  std::map<std::string, std::string> texts;
  std::map<std::string, std::stringbuf> logs;
  bool logs_open = true;

  void ServeTo(delta::SimContext& ctx) {
    delta::SdfFileAccess& access = ctx.FileTables().sdf;
    access.read = [this](const std::string& name) {
      const auto kFound = texts.find(name);
      return kFound == texts.end() ? std::nullopt
                                   : std::optional<std::string>(kFound->second);
    };
    access.open_log = [this](const std::string& name) {
      return logs_open ? std::make_unique<std::ostream>(&logs[name]) : nullptr;
    };
  }
};
