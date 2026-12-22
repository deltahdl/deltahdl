#pragma once

#include <gtest/gtest.h>

#include <ctime>
#include <map>
#include <memory>
#include <ostream>
#include <sstream>
#include <string>
#include <vector>

#include "fixture_memory_vcd.h"
#include "fixture_simulator.h"
#include "helpers_text_lines.h"
#include "helpers_text_section.h"
#include "simulator/vcd_dump_state.h"
#include "simulator/vcd_writer.h"

struct MemoryDumpRun {
  std::map<std::string, std::stringbuf> files;
  std::vector<std::string> folders_checked;
  bool files_open = true;
  bool folders_are_writable = true;
  SimFixture f;

  MemoryDumpRun() {
    VcdFileAccess& access = f.ctx.Vcd().files;
    access.open = [this](const std::string& name) {
      std::unique_ptr<VcdWriter> writer;
      if (files_open) {
        writer = std::make_unique<VcdWriter>(
            std::make_unique<std::ostream>(&files[name]),
            [](const std::time_t*, std::tm* parts) {
              return FixedVcdTime(parts);
            });
      }
      return writer;
    };
    access.folder_is_writable = [this](const std::string& folder) {
      folders_checked.push_back(folder);
      return folders_are_writable;
    };
  }

  void Run(const std::string& src) {
    auto* design = ElaborateSrc(src, f);
    ASSERT_NE(design, nullptr) << src;
    LowerAndRun(design, f);
    f.ctx.CloseVcdDump();
  }

  std::string Names() const {
    std::string names;
    for (const auto& file : files) {
      names += file.first;
      names += ' ';
    }
    return names;
  }

  std::string OnlyFile() const {
    if (files.size() != 1) {
      ADD_FAILURE() << "the files written are: " << Names();
      return "";
    }
    return files.begin()->second.str();
  }
};

inline std::string DumpedValues(const std::string& file) {
  return TextBetween(file + "<end of file>", "$enddefinitions $end\n",
                     "<end of file>");
}

inline std::string DumpOutline(const std::string& file) {
  std::string outline;
  for (const std::string& line :
       Lines(TextBetween(TextFrom(file, "$scope"), "", "$enddefinitions"))) {
    const std::vector<std::string> kWords = Tokens(line);
    if (kWords[0] == "$upscope") {
      outline += "} ";
    } else if (kWords[0] == "$scope") {
      outline += kWords[1];
      outline += ' ';
      outline += kWords[2];
      outline += "{ ";
    } else {
      outline += kWords[4];
      outline += ' ';
    }
  }
  return outline;
}
