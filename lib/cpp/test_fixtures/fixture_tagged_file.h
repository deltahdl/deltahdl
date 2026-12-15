#pragma once

#include <cstdint>
#include <filesystem>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_temp_file.h"
#include "lexer/lexer.h"
#include "parser/library_map.h"
#include "parser/parser.h"

using namespace delta;

struct TaggedFile {
  SourceManager mgr;
  ReadTrackedDiagEngine diag{mgr};
  Diagnosed diagnosed{diag};
  Arena arena;
  CompilationUnit* unit = nullptr;

  TaggedFile(const LibraryMap& map, const std::filesystem::path& path) {
    uint32_t fid = mgr.AddFile(path.string(), SlurpFile(path.string()));
    Lexer lexer(mgr.FileContent(fid), fid, diag);
    Parser parser(lexer, arena, diag);
    unit = parser.Parse();
    if (unit != nullptr && !diag.HasErrors()) {
      std::string file = path.string();
      map.TagCompilationUnit(
          *unit, [&file](SourceLoc) -> std::string_view { return file; },
          CanonicalSourcePath, diag);
    }
    diagnosed.Record(path.string());
  }

  std::string_view Library() const {
    if (unit == nullptr || unit->modules.size() != 1u) return {};
    return unit->modules[0]->library;
  }
};
