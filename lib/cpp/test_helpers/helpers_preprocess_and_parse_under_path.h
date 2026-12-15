#pragma once

#include <string>
#include <utility>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "fixture_preprocessor.h"
#include "lexer/lexer.h"
#include "parser/parser.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

inline void PreprocessAndParseUnder(const std::string& path,
                                    const std::string& src, PreprocFixture& f,
                                    Arena& arena, PreprocConfig cfg = {}) {
  auto fid = f.mgr.AddFile(path, src);
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  auto out = pp.Preprocess(fid);
  auto out_fid =
      f.mgr.AddPreprocessedFile("<preprocessed>", out, pp.LineOrigins());
  Lexer lexer(f.mgr.FileContent(out_fid), out_fid, f.diag,
              TextOrigin::kPreprocessorOutput);
  Parser parser(lexer, arena, f.diag);
  parser.Parse();
}

inline std::string FirstErrorLocation(PreprocFixture& f) {
  const Diagnostic* first = f.diag.Diagnostics().Find(
      [](const Diagnostic& d) { return d.severity == DiagSeverity::kError; });
  return first == nullptr ? "<no error was reported>"
                          : f.mgr.FormatLoc(first->loc);
}
