#pragma once

#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_diagnosed.h"
#include "lexer/lexer.h"
#include "parser/parser.h"

using namespace delta;

struct CheckerElabFixture {
  SourceManager mgr;
  Arena arena;
  ReadTrackedDiagEngine diag{mgr};
  Diagnosed diagnosed{diag};
};

inline RtlirDesign* ElaborateSource(const std::string& src,
                                    CheckerElabFixture& f,
                                    std::string_view top_name) {
  auto fid = f.mgr.AddFile("<test>", src);
  Lexer lexer(f.mgr.FileContent(fid), fid, f.diag);
  Parser parser(lexer, f.arena, f.diag);
  auto* cu = parser.Parse();
  Elaborator elab(f.arena, f.diag, cu);
  auto* design = elab.Elaborate(top_name);
  f.diagnosed.Record(src);
  return design;
}
