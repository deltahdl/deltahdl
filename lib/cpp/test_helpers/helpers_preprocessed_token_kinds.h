#pragma once

#include <string>
#include <string_view>
#include <vector>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_lex_all.h"
#include "lexer/lexer.h"
#include "lexer/token.h"

using namespace delta;

inline std::vector<TokenKind> KindsOf(const std::string& preprocessed,
                                      std::string_view text) {
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  auto fid = mgr.AddFile("<test>", preprocessed);
  Lexer lexer(mgr.FileContent(fid), fid, diag, TextOrigin::kPreprocessorOutput);
  std::vector<TokenKind> kinds;
  for (const auto& tok : LexAll(lexer)) {
    if (tok.text == text) kinds.push_back(tok.kind);
  }
  return kinds;
}
