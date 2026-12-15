#pragma once

#include <cstdint>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "driver/source_units.h"
#include "fixture_diagnosed.h"
#include "lexer/lexer.h"
#include "parser/ast_design.h"
#include "parser/ast_specify.h"
#include "parser/library_map.h"
#include "parser/parser.h"

using namespace delta;

struct MappedUnit {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Arena arena;
  LibraryMap map;
  PreprocResult pp;
  CompilationUnit* unit = nullptr;
  std::error_code lookup_failure;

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
    if (unit == nullptr || diag.Engine().HasErrors()) return false;
    return map.TagCompilationUnit(
        *unit,
        [this](SourceLoc loc) { return SourceFileHoldingLine(pp, loc.line); },
        [this](std::string_view file, std::error_code& ec) {
          ec = lookup_failure;
          return "rtl/" + std::string(file);
        },
        diag);
  }
};
