#pragma once

#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_diagnosed.h"
#include "lexer/lexer.h"
#include "parser/parser.h"

using namespace delta;

struct SynthFixture {
  SourceManager src_mgr;
  ReadTrackedDiagEngine diag{src_mgr};
  Diagnosed diagnosed{diag};
  Arena arena;
};

inline const RtlirModule* ElaborateSrc(SynthFixture& f,
                                       const std::string& src) {
  auto fid = f.src_mgr.AddFile("<test>", src);
  Lexer lexer(f.src_mgr.FileContent(fid), fid, f.diag);
  Parser parser(lexer, f.arena, f.diag);
  auto* cu = parser.Parse();
  f.diagnosed.Record(src);
  if (!cu || cu->modules.empty()) return nullptr;
  Elaborator elab(f.arena, f.diag, cu);
  auto* design = elab.Elaborate(cu->modules.back()->name);
  f.diagnosed.Record(src);
  if (!design || design->top_modules.empty()) return nullptr;
  return design->top_modules[0];
}

inline const Diagnostic* FindDiag(const SynthFixture& f,
                                  std::string_view message) {
  return f.diag.Diagnostics().Find(
      [message](const Diagnostic& diag) { return diag.message == message; });
}
