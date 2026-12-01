#pragma once

#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "driver/source_units.h"
#include "lexer/lexer.h"
#include "parser/ast_design.h"
#include "parser/ast_specify.h"
#include "parser/library_map.h"
#include "parser/parser.h"

using namespace delta;

// A library map read from text, its paths relative to no directory, and one
// compilation unit whose lines stand for the source files `Tag` names, each
// from its first line on, as one unit preprocessed from several files on the
// command line does. Each file name is matched against the map as the path
// rtl/<name>, the form the run's canonical path takes, while a report names
// the file as written.
struct MappedUnit {
  SourceManager mgr;
  DiagEngine diag{mgr};
  Arena arena;
  LibraryMap map;
  PreprocResult pp;
  CompilationUnit* unit = nullptr;

  explicit MappedUnit(const std::string& map_text) {
    map.ResolvePositionsAgainst(mgr);
    uint32_t fid = mgr.AddFile("lib.map", map_text);
    Lexer lexer(mgr.FileContent(fid), fid, diag);
    Parser parser(lexer, arena, diag);
    for (const LibraryDecl* lib : parser.ParseLibraryText()->libraries) {
      map.AddDeclaration(*lib, "");
    }
  }

  bool Tag(const std::string& source,
           std::vector<std::pair<uint32_t, std::string>> first_lines) {
    pp.file_first_lines = std::move(first_lines);
    uint32_t fid = mgr.AddFile("unit.sv", source);
    Lexer lexer(mgr.FileContent(fid), fid, diag);
    Parser parser(lexer, arena, diag);
    unit = parser.Parse();
    if (unit == nullptr || diag.HasErrors()) return false;
    return map.TagCompilationUnit(
        *unit,
        [this](SourceLoc loc) { return SourceFileHoldingLine(pp, loc.line); },
        [](std::string_view file) { return "rtl/" + std::string(file); },
        diag);
  }
};
