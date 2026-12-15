#pragma once

#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_recorded_run.h"
#include "helpers_lex_all.h"
#include "lexer/lexer.h"
#include "lexer/token.h"

using namespace delta;

struct LexOneResult : RecordedRun {
  Token token;
};

inline LexOneResult LexOne(const std::string& src) {
  LexOneResult result;
  DiagEngine diag(result.mgr);
  auto fid = result.mgr.AddFile("<test>", src);
  Lexer lexer(result.mgr.FileContent(fid), fid, diag);
  result.token = lexer.Next();
  RecordDiagnostics(diag, result);
  return result;
}

struct LexAllResult {
  std::vector<Token> tokens;
  bool has_errors;
};

inline std::vector<Token> Lex(const std::string& src,
                              TextOrigin origin = TextOrigin::kUserSource) {
  static SourceManager mgr;
  auto fid = mgr.AddFile("<test>", src);
  DiagEngine diag(mgr);
  Lexer lexer(mgr.FileContent(fid), fid, diag, origin);
  std::vector<Token> tokens = LexAll(lexer);
  EXPECT_FALSE(diag.HasErrors())
      << "the source drew a lexical error, which a case that expects one reads "
         "from LexDiagnostics or LexWithDiag:\n"
      << src;
  return tokens;
}

inline std::vector<Diagnostic> LexDiagnostics(const std::string& src) {
  static SourceManager mgr;
  DiagEngine diag(mgr);
  auto fid = mgr.AddFile("<test>", src);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  LexAll(lexer);
  return diag.Diagnostics();
}

inline LexAllResult LexWithDiag(const std::string& src) {
  static SourceManager mgr;
  DiagEngine diag(mgr);
  auto fid = mgr.AddFile("<test>", src);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  auto tokens = LexAll(lexer);
  return {tokens, diag.HasErrors()};
}
