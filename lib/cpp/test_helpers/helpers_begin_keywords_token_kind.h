#pragma once

#include <gtest/gtest.h>

#include <string>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_preprocessor.h"
#include "helpers_lex_all.h"
#include "lexer/lexer.h"
#include "lexer/token.h"

using namespace delta;

inline void ExpectBeginKeywordsTokenKind(const std::string& version,
                                         const std::string& token_text,
                                         TokenKind expected_kind) {
  PreprocFixture f;
  auto out = Preprocess("`begin_keywords \"" + version + "\"\n" + token_text +
                            "\n`end_keywords\n",
                        f);
  EXPECT_FALSE(f.diag.HasErrors());

  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  auto fid = mgr.AddFile("<test>", out);
  Lexer lexer(mgr.FileContent(fid), fid, diag, TextOrigin::kPreprocessorOutput);
  auto tokens = LexAll(lexer);

  bool found = false;
  for (const auto& tok : tokens) {
    if (tok.text == token_text) {
      EXPECT_EQ(tok.kind, expected_kind);
      found = true;
    }
  }
  EXPECT_TRUE(found);
}
